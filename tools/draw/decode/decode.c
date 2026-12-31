/* decode <decoders> <id> <samples per second> <samples> <bytes per sample> [channel=bit ...] [-o option=value ...]
 *
 * Run one unmodified libsigrokdecode decoder and print the first sample, last sample, class and text.
 * decode <decoders> <id> lists the channels, options and classes of a decoder.
 */
#include <glib.h>
#include <libsigrokdecode.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x) do { int e = (x); if (e != SRD_OK) { fprintf(stderr, "%s: %s\n", #x, srd_strerror(e)); return 1; } } while (0)

static void said(struct srd_proto_data *p, void *u) {
  struct srd_proto_data_annotation *a = p->data;
  char **class = g_slist_nth_data(p->pdo->di->decoder->annotations, a->ann_class);
  (void)u;
  printf("%lu\t%lu\t%s\t%s\n", (unsigned long)p->start_sample, (unsigned long)p->end_sample, class ? class[0] : "?", a->ann_text[0]);
}

static struct srd_decoder_option *option(struct srd_decoder *d, const char *id) {
  for (GSList *l = d->options; l; l = l->next)
    if (!strcmp(((struct srd_decoder_option *)l->data)->id, id)) return l->data;
  return NULL;
}

static int list(struct srd_decoder *d) {
  for (GSList *l = d->channels; l; l = l->next) printf("channel %s: %s\n", ((struct srd_channel *)l->data)->id, ((struct srd_channel *)l->data)->desc);
  for (GSList *l = d->opt_channels; l; l = l->next) printf("optional %s: %s\n", ((struct srd_channel *)l->data)->id, ((struct srd_channel *)l->data)->desc);
  for (GSList *l = d->options; l; l = l->next) {
    struct srd_decoder_option *o = l->data;
    printf("option %s = %s: %s\n", o->id, g_variant_print(o->def, FALSE), o->desc);
  }
  for (GSList *l = d->annotations; l; l = l->next) printf("class %s\n", ((char **)l->data)[0]);
  return 0;
}

int main(int n, char **v) {
  struct srd_session *session;
  struct srd_decoder_inst *inst;
  struct srd_decoder *d;
  GHashTable *channels = g_hash_table_new(g_str_hash, g_str_equal), *options = g_hash_table_new(g_str_hash, g_str_equal);
  gchar *samples;
  gsize length;
  int i, unit, after = 0;
  if (n != 3 && n < 6) return 2;
  srd_log_loglevel_set(SRD_LOG_WARN);
  CHECK(srd_init(v[1]));
  CHECK(srd_decoder_load(v[2]));
  d = srd_decoder_get_by_id(v[2]);
  if (n == 3) return list(d);
  unit = atoi(v[5]);
  for (i = 6; i < n; i++) {
    char *value = strchr(v[i], '=');
    if (!strcmp(v[i], "-o")) { after = 1; continue; }
    if (!value) return 2;
    *value++ = 0;
    if (!after) {
      g_hash_table_insert(channels, v[i], g_variant_ref_sink(g_variant_new_int32(atoi(value))));
    } else {
      struct srd_decoder_option *o = option(d, v[i]);
      GVariant *x;
      if (!o) { fprintf(stderr, "no option %s\n", v[i]); return 2; }
      if (g_variant_is_of_type(o->def, G_VARIANT_TYPE_STRING)) x = g_variant_new_string(value);
      else if (g_variant_is_of_type(o->def, G_VARIANT_TYPE_DOUBLE)) x = g_variant_new_double(atof(value));
      else x = g_variant_new_int64(atoll(value));
      g_hash_table_insert(options, v[i], g_variant_ref_sink(x));
    }
  }
  CHECK(srd_session_new(&session));
  inst = srd_inst_new(session, v[2], options);
  if (!inst) return 1;
  CHECK(srd_inst_channel_set_all(inst, channels));
  CHECK(srd_pd_output_callback_add(session, SRD_OUTPUT_ANN, said, NULL));
  CHECK(srd_session_metadata_set(session, SRD_CONF_SAMPLERATE, g_variant_new_uint64(strtoull(v[3], 0, 10))));
  CHECK(srd_session_start(session));
  if (!g_file_get_contents(v[4], &samples, &length, NULL)) return 1;
  for (uint64_t total = length / unit, at = 0, k; at < total; at += k) {
    k = MIN(1 << 16, total - at);
    CHECK(srd_session_send(session, at, at + k, (uint8_t *)samples + at * unit, k * unit, unit));
  }
  CHECK(srd_session_send_eof(session));
  srd_session_destroy(session);
  srd_exit();
  return 0;
}
