# Run the Verilog in Icarus with Python tests via cocotb (https://docs.cocotb.org).
# See COCOTB_TEST_MODULES below. Based on the Tiny Tapeout template.
#
#   make                              the whole suite, on the Verilog in ../src
#   make COCOTB_TEST_FILTER=<name>    one test
#   make GATES=yes                    on the netlist of a finished layout, in gate_level_netlist.v

# Defaults.
SIM ?= icarus
FST ?= -fst
TOPLEVEL_LANG ?= verilog
SRC_DIR = $(PWD)/../src
PROJECT_SOURCES = corollary_fifo.sv corollary_host_spi.sv corollary_sm.sv tt_um_robertboy18_corollary.sv

ifneq ($(GATES),yes)

# The chip as it is written in Verilog.
SIM_BUILD				= sim_build/rtl
VERILOG_SOURCES += $(addprefix $(SRC_DIR)/,$(PROJECT_SOURCES))

else

# The netlist of the layout, with the Verilog models of the cells it's made of.
SIM_BUILD				= sim_build/gl
COMPILE_ARGS    += -DGL_TEST
COMPILE_ARGS    += -DFUNCTIONAL
COMPILE_ARGS    += -DSIM
# The cell models use ifnone in their specify blocks, which Icarus Verilog refuses. We don't
# simulate delays here, so we leave these blocks out.
COMPILE_ARGS    += -gno-specify
# The cell models come with the PDK, the factory's files about its process (ihp-sg13cmos5l or
# ihp-sg13g2).
PDK ?= ihp-sg13cmos5l
PDK_CELL_PREFIX = $(patsubst ihp-%,%,$(PDK))
PDK_LIBS_REF = $(PDK_ROOT)/$(PDK)/libs.ref
VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_io/verilog/$(PDK_CELL_PREFIX)_io.v
# Newer versions of the PDK have some of the models (the user-defined primitives) in a file of their
# own.
VERILOG_SOURCES += $(wildcard $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_udp.v)
VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_stdcell.v

# The workflow that makes the layout copies its netlist to this place.
VERILOG_SOURCES += $(PWD)/gate_level_netlist.v

endif

# So that `include` finds the files of the design.
COMPILE_ARGS 		+= -I$(SRC_DIR)

# The Verilog around the chip that the tests see.
VERILOG_SOURCES += $(PWD)/tb.v
TOPLEVEL = tb

# The test modules, with commas between them and without .py.
COCOTB_TEST_MODULES = test,test_driver,test_host_rtl
# test_host_rtl is in ../host, with the driver.
export PYTHONPATH := $(PWD)/../host:$(PYTHONPATH)

# cocotb's own rules do the rest.
include $(shell cocotb-config --makefiles)/Makefile.sim
