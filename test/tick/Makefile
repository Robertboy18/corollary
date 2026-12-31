# Compare one clock of src/corollary_sm.sv with lean/Corollary/Tick.lean.
#
#   make                   100,000 vectors from seed 1
#   make N=1000000 SEED=7  another count and seed
#   make VECTORS=<file>    an existing vector file
#
# The vector file is written by `lake exe corollary tick` and is not committed.  Results are in
# results.xml; check them with `python -m cocotb_tools.check_results results.xml`.

SIM ?= icarus
TOPLEVEL_LANG ?= verilog
SRC_DIR = $(CURDIR)/../../src
N ?= 100000
SEED ?= 1
VECTORS ?= $(CURDIR)/vectors-$(SEED)-$(N).txt
export COROLLARY_TICK_VECTORS = $(VECTORS)

VERILOG_SOURCES = $(SRC_DIR)/corollary_fifo.sv $(SRC_DIR)/corollary_sm.sv $(CURDIR)/tick_tb.v
COCOTB_TOPLEVEL = tick_tb
COCOTB_TEST_MODULES = test_tick
CUSTOM_SIM_DEPS += $(VECTORS)

include $(shell cocotb-config --makefiles)/Makefile.sim

$(VECTORS):
	cd $(CURDIR)/../../lean && lake exe corollary tick $(SEED) $(N) $(VECTORS)
