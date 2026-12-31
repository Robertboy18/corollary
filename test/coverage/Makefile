# Measure src/ coverage with Verilator using ../test.py and ../test_driver.py.
# The Icarus run in ../Makefile remains the reference.
#
#   make           run the suite on the Verilator model with line, branch, expression and toggle
#                  coverage; writes results.xml and coverage.dat
#   make report    per-module figures and uncovered points (summary.py) and annotated sources
#                  in annotated/
#   COROLLARY_SCENARIOS=<dir> make COVERAGE_FILE=<file>    coverage of another scenario directory
#
# Needs Verilator 5.036 or newer on PATH (cocotb 2.0.1 refuses older versions).

SIM = verilator
TOPLEVEL_LANG = verilog
TEST_DIR = $(CURDIR)/..
SRC_DIR = $(CURDIR)/../../src
PROJECT_SOURCES = corollary_fifo.sv corollary_host_spi.sv corollary_sm.sv tt_um_robertboy18_corollary.sv
VERILOG_SOURCES = $(addprefix $(SRC_DIR)/,$(PROJECT_SOURCES)) $(TEST_DIR)/tb.v
COCOTB_TOPLEVEL = tb
COCOTB_TEST_MODULES = test,test_driver
COVERAGE_FILE ?= coverage.dat

# the test modules live one directory up
export PYTHONPATH := $(TEST_DIR):$(PYTHONPATH)

EXTRA_ARGS += --coverage -Wno-fatal --no-timing
SIM_ARGS += +verilator+coverage+file+$(COVERAGE_FILE)

include $(shell cocotb-config --makefiles)/Makefile.sim

report:
	verilator_coverage --annotate annotated --annotate-min 1 $(COVERAGE_FILE)
	python3 summary.py $(COVERAGE_FILE)
