module

public import HypercubeC10Turan.CertData

set_option autoImplicit false
set_option maxHeartbeats 40000000

@[expose] public section

namespace HypercubeC10Turan

def u2Rows_empty : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 0 []) 1 0 231
def u2Rows_singleEdge : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 1 []) 232 0 180
def u2Rows_parallelPair : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 2 []) 412 0 148
def u2Rows_adjacentPair : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 3 []) 560 0 112
def u2Rows_threeEdgePath : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 4 []) 672 0 60
def u2Rows_fourCycle : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 5 []) 732 0 34

theorem cert_u2Bound_empty : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 231 u2Rows_empty = true := by decide +kernel

theorem cert_u2Bound_singleEdge : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 180 u2Rows_singleEdge = true := by decide +kernel

theorem cert_u2Bound_parallelPair : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 148 u2Rows_parallelPair = true := by decide +kernel

theorem cert_u2Bound_adjacentPair : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 112 u2Rows_adjacentPair = true := by decide +kernel

theorem cert_u2Bound_threeEdgePath : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 60 u2Rows_threeEdgePath = true := by decide +kernel

theorem cert_u2Bound_fourCycle : HypercubeC10Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 34 u2Rows_fourCycle = true := by decide +kernel

end HypercubeC10Turan
