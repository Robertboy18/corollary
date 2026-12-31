// Four 32-bit entries, synchronous operation and asynchronous reset.
//
// If both happen together, pop the old head before appending the new word.
// This matches the host pop and machine push in the Lean model.
// full and empty describe the start of the cycle. Callers must avoid
// overflow and underflow.

`default_nettype none

module corollary_fifo #(
    parameter integer DEPTH_LOG2 = 2
) (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        push,
    input  wire [31:0] wdata,
    input  wire        pop,
    output wire [31:0] rdata,
    output wire        full,
    output wire        empty,
    output wire [DEPTH_LOG2:0] level
);
  localparam integer DEPTH = 1 << DEPTH_LOG2;

  reg [31:0] mem [0:DEPTH-1];   // one register per entry (generate below)
  reg [DEPTH_LOG2-1:0] rd_ptr;
  reg [DEPTH_LOG2-1:0] wr_ptr;
  reg [DEPTH_LOG2:0]   count;

  assign rdata = mem[rd_ptr];
  assign full  = count[DEPTH_LOG2];
  assign empty = (count == 0);
  assign level = count;

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      rd_ptr <= 0;
      wr_ptr <= 0;
      count  <= 0;
    end else begin
      if (push) wr_ptr <= wr_ptr + 1'b1;
      if (pop)  rd_ptr <= rd_ptr + 1'b1;
      case ({push, pop})
        2'b10: count <= count + 1'b1;
        2'b01: count <= count - 1'b1;
        default: count <= count;
      endcase
    end
  end

  // Storage: one asynchronously reset register per entry, written when selected.  Written this
  // way (rather than as an indexed part-select of a flat vector) so that synthesis builds a
  // mux tree for the read and a plain decoder for the write.
  genvar e;
  generate
    for (e = 0; e < DEPTH; e = e + 1) begin : entry
      always @(posedge clk or negedge rst_n) begin
        if (!rst_n) mem[e] <= 32'd0;
        else if (push && wr_ptr == e) mem[e] <= wdata;
      end
    end
  endgenerate

endmodule

`default_nettype wire
