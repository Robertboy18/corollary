// $split(n) forks n workers numbered 0 through n-1. At $gather, worker 0 waits for the rest.
// Load delays once before forking. Icarus takes nearly an hour to read them.
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>
#include <vpi_user.h>

static PLI_INT32 split(PLI_BYTE8 *u) {
  vpiHandle call = vpi_handle(vpiSysTfCall, 0), args = vpi_iterate(vpiArgument, call);
  s_vpi_value v;
  int n, k;
  (void)u;
  v.format = vpiIntVal;
  vpi_get_value(vpi_scan(args), &v);
  vpi_free_object(args);
  n = v.value.integer;
  fflush(0);
  for (k = 1; k < n; k++)
    if (fork() == 0) break;
  v.value.integer = k == n ? 0 : k;
  vpi_put_value(call, &v, 0, vpiNoDelay);
  return 0;
}

static PLI_INT32 gather(PLI_BYTE8 *u) {
  (void)u;
  fflush(0);
  while (wait(0) > 0) {}
  return 0;
}

static PLI_INT32 size(PLI_BYTE8 *u) { (void)u; return 32; }

static void names(void) {
  s_vpi_systf_data s = {vpiSysFunc, vpiIntFunc, "$split", split, 0, size, 0}, g = {vpiSysTask, 0, "$gather", gather, 0, 0, 0};
  vpi_register_systf(&s);
  vpi_register_systf(&g);
}

void (*vlog_startup_routines[])(void) = {names, 0};
