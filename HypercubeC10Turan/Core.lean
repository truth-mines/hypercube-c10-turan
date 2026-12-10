module

public import HypercubeC10Turan.KroneckerSDP.Core

/-!
# Zero-Import Pure-Kernel Core for the Clean-`Q_4` Hypercube `C_10` Turan Bound (`< 27/100`)
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC10Turan

def SCALE_S : Nat := 256
def SCALE_S2 : Nat := 65536
def DENOM : Nat := 6291456
def TARGET_NUM : Nat := 1698693
def D2_INT : Nat := 1122558
def D1_INT : Nat := 3900509
def Q2_DIM : Nat := 7
def Q1_DIM : Nat := 4
def Q2_BIAS : Nat := 544
def Q2_CBASE : Nat := 1088
def Q2_RBASE : Nat := 8388608
def Q2_SHIFTDIV : Nat := 348449143727040986586495598010130648530944
def VEC_BASE : Nat := 2923003274661805836407369665432566039311865085952
def SUM_BASE : Nat := 8192
def FACE_BASE : Nat := 1152921504606846976
def UB_BASE : Nat := 16777216
def CLEAN_Q3_COUNT : Nat := 1969
def GLOBAL_ROW_COUNT : Nat := 766

def c10Spec : HypercubeC10Turan.KroneckerSDP.PackingSpec :=
  ⟨Q2_DIM, Q2_BIAS, Q2_CBASE, Q2_RBASE, Q2_SHIFTDIV⟩

inductive ChunkTree where
  | leaf (val : Nat)
  | node (left right : ChunkTree)

def ChunkTree.get : ChunkTree -> Nat -> Nat
  | .leaf v, _ => v
  | .node l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then l.get (Nat.div idx 2) else r.get (Nat.div idx 2)

def bit (m i : Nat) : Nat := Nat.mod (Nat.div m (Nat.pow 2 i)) 2

def popcountList (m : Nat) : List Nat -> Nat
  | [] => 0
  | e :: rest => Nat.add (bit m e) (popcountList m rest)

def popcountN : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, m => Nat.add (Nat.mod m 2) (popcountN n (Nat.div m 2))

def extractMaskGo (m : Nat) : Nat -> List Nat -> Nat
  | _, [] => 0
  | pow2, e :: rest => Nat.add (Nat.mul (bit m e) pow2) (extractMaskGo m (Nat.mul pow2 2) rest)

def extractMask (m : Nat) (es : List Nat) : Nat := extractMaskGo m 1 es

def permMaskGo (m : Nat) : Nat -> List Nat -> Nat
  | _, [] => 0
  | idx, ni :: rest => Nat.add (Nat.mul (bit m idx) (Nat.pow 2 ni)) (permMaskGo m (Nat.add idx 1) rest)

def permMask (m : Nat) (ep : List Nat) : Nat := permMaskGo m 0 ep

def hasAllEdges (m : Nat) : List Nat -> Bool
  | [] => true
  | e :: rest => if Nat.beq (bit m e) 1 then hasAllEdges m rest else false

def scatterBitsGo (src : Nat) : Nat -> List Nat -> Nat
  | _, [] => 0
  | idx, dst :: rest => Nat.add (Nat.mul (bit src idx) (Nat.pow 2 dst)) (scatterBitsGo src (Nat.add idx 1) rest)

def q3Edges : List (Nat × Nat) := [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7)]
def q2InQ3 : List Nat := [0, 1, 4, 5]
def extInQ3 : List Nat := [2, 3, 6, 7, 8, 9, 10, 11]
def q3C6EdgeLists : List (List Nat) := [[4, 1, 5, 9, 2, 8], [0, 9, 7, 3, 6, 8], [0, 5, 1, 10, 6, 8], [4, 10, 3, 7, 2, 8], [0, 9, 2, 6, 10, 4], [5, 1, 10, 6, 2, 9], [0, 9, 7, 3, 10, 4], [5, 1, 10, 3, 7, 9], [4, 1, 11, 3, 6, 8], [0, 5, 11, 3, 6, 8], [4, 1, 11, 7, 2, 8], [0, 5, 11, 7, 2, 8], [5, 11, 3, 6, 2, 9], [0, 9, 7, 11, 1, 4], [0, 5, 11, 3, 10, 4], [1, 11, 7, 2, 6, 10]]
def q3FaceExtEdges : List (List Nat × List Nat) := [([4, 6, 8, 10], [5, 7, 9, 11, 0, 1, 2, 3]), ([5, 7, 9, 11], [4, 6, 8, 10, 0, 1, 2, 3]), ([0, 2, 8, 9], [1, 3, 10, 11, 4, 5, 6, 7]), ([1, 3, 10, 11], [0, 2, 8, 9, 4, 5, 6, 7]), ([0, 1, 4, 5], [2, 3, 6, 7, 8, 9, 10, 11]), ([2, 3, 6, 7], [0, 1, 4, 5, 8, 9, 10, 11])]
def q3Q1Pairs : List (Nat × List Nat × List Nat) := [(0, [4, 5, 1], [8, 9, 2]), (1, [4, 5, 0], [10, 11, 3]), (2, [6, 7, 3], [8, 9, 0]), (3, [6, 7, 2], [10, 11, 1]), (4, [0, 1, 5], [8, 10, 6]), (5, [0, 1, 4], [9, 11, 7]), (6, [2, 3, 7], [8, 10, 4]), (7, [2, 3, 6], [9, 11, 5]), (8, [0, 2, 9], [4, 6, 10]), (9, [0, 2, 8], [5, 7, 11]), (10, [1, 3, 11], [4, 6, 8]), (11, [1, 3, 10], [5, 7, 9])]
def q4FacetEdges : List (List Nat) := [[8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 2, 4, 6, 16, 17, 20, 21, 24, 25, 28, 29], [1, 3, 5, 7, 18, 19, 22, 23, 26, 27, 30, 31], [0, 1, 4, 5, 8, 9, 12, 13, 24, 25, 26, 27], [2, 3, 6, 7, 10, 11, 14, 15, 28, 29, 30, 31], [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19], [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23]]
def loInQ4 : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19]
def hiInQ4 : List Nat := [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23]
def pairings24 : List (Nat × Nat × Nat × Nat) := [(0, 0, 2, 0), (0, 1, 3, 0), (1, 0, 2, 1), (1, 1, 3, 1), (0, 2, 4, 0), (0, 3, 5, 0), (1, 2, 4, 1), (1, 3, 5, 1), (0, 4, 6, 0), (0, 5, 7, 0), (1, 4, 6, 1), (1, 5, 7, 1), (2, 2, 4, 2), (2, 3, 5, 2), (3, 2, 4, 3), (3, 3, 5, 3), (2, 4, 6, 2), (2, 5, 7, 2), (3, 4, 6, 3), (3, 5, 7, 3), (4, 4, 6, 4), (4, 5, 7, 4), (5, 4, 6, 5), (5, 5, 7, 5)]
def loToSide : List (List (Nat × Nat)) := [[(4, 0), (6, 1), (8, 4), (10, 5)], [(5, 0), (7, 1), (9, 4), (11, 5)], [(0, 0), (2, 1), (8, 4), (9, 5)], [(1, 0), (3, 1), (10, 4), (11, 5)], [(0, 0), (1, 1), (4, 4), (5, 5)], [(2, 0), (3, 1), (6, 4), (7, 5)]]
def hiToSide : List (List (Nat × Nat)) := [[(4, 2), (6, 3), (8, 6), (10, 7)], [(5, 2), (7, 3), (9, 6), (11, 7)], [(0, 2), (2, 3), (8, 6), (9, 7)], [(1, 2), (3, 3), (10, 6), (11, 7)], [(0, 2), (1, 3), (4, 6), (5, 7)], [(2, 2), (3, 3), (6, 6), (7, 7)]]
def pilToSide : List (List (Nat × Nat)) := [[(0, 8), (2, 9), (4, 10), (6, 11)], [(1, 8), (3, 9), (5, 10), (7, 11)], [(0, 8), (1, 9), (4, 10), (5, 11)], [(2, 8), (3, 9), (6, 10), (7, 11)], [(0, 8), (1, 9), (2, 10), (3, 11)], [(4, 8), (5, 9), (6, 10), (7, 11)]]
def hiFaceSrcEdges : List (List Nat) := [[4, 6, 8, 10], [5, 7, 9, 11], [0, 2, 8, 9], [1, 3, 10, 11], [0, 1, 4, 5], [2, 3, 6, 7]]
def q4B5EdgeLists : List (List Nat) := [[3, 10, 16, 24, 4], [2, 16, 24, 12, 5], [11, 2, 16, 24, 12], [10, 16, 24, 4, 13], [11, 17, 0, 24, 12], [3, 18, 8, 24, 4], [1, 8, 24, 20, 6], [0, 24, 20, 14, 7], [9, 0, 24, 20, 14], [8, 24, 20, 6, 15], [19, 1, 8, 24, 20], [19, 9, 0, 24, 20], [8, 24, 4, 21, 15], [18, 8, 24, 4, 21], [0, 24, 12, 22, 7], [17, 0, 24, 12, 22], [16, 24, 12, 5, 23], [16, 24, 4, 13, 23], [10, 16, 0, 25, 13], [3, 11, 17, 25, 4], [11, 17, 25, 4, 12], [2, 17, 25, 13, 5], [10, 2, 17, 25, 13], [3, 19, 9, 25, 4], [9, 25, 4, 20, 14], [19, 9, 25, 4, 20], [1, 9, 25, 21, 6], [9, 25, 21, 6, 14], [0, 25, 21, 15, 7], [8, 0, 25, 21, 15], [18, 8, 0, 25, 21], [18, 1, 9, 25, 21], [17, 25, 4, 12, 22], [17, 25, 13, 5, 22], [0, 25, 13, 23, 7], [16, 0, 25, 13, 23], [2, 16, 8, 26, 5], [2, 10, 18, 26, 5], [3, 18, 26, 12, 4], [11, 3, 18, 26, 12], [10, 18, 26, 5, 13], [11, 19, 1, 26, 12], [1, 26, 12, 20, 6], [19, 1, 26, 12, 20], [18, 26, 12, 4, 21], [18, 26, 5, 13, 21], [0, 8, 26, 22, 7], [1, 26, 22, 14, 6], [9, 1, 26, 22, 14], [8, 26, 22, 7, 15], [17, 0, 8, 26, 22], [17, 9, 1, 26, 22], [8, 26, 5, 23, 15], [16, 8, 26, 5, 23], [2, 17, 9, 27, 5], [10, 18, 1, 27, 13], [2, 11, 19, 27, 5], [11, 19, 27, 5, 12], [3, 19, 27, 13, 4], [10, 3, 19, 27, 13], [19, 27, 5, 12, 20], [19, 27, 13, 4, 20], [1, 27, 13, 21, 6], [18, 1, 27, 13, 21], [9, 27, 5, 22, 14], [17, 9, 27, 5, 22], [0, 9, 27, 23, 7], [9, 27, 23, 7, 14], [1, 27, 23, 15, 6], [8, 1, 27, 23, 15], [16, 8, 1, 27, 23], [16, 0, 9, 27, 23], [1, 8, 16, 28, 6], [0, 16, 28, 14, 7], [9, 0, 16, 28, 14], [8, 16, 28, 6, 15], [9, 17, 2, 28, 14], [1, 18, 10, 28, 6], [3, 10, 28, 20, 4], [2, 28, 20, 12, 5], [11, 2, 28, 20, 12], [10, 28, 20, 4, 13], [19, 3, 10, 28, 20], [19, 11, 2, 28, 20], [10, 28, 6, 21, 13], [18, 10, 28, 6, 21], [2, 28, 14, 22, 5], [17, 2, 28, 14, 22], [16, 28, 14, 7, 23], [16, 28, 6, 15, 23], [27, 1, 8, 16, 28], [27, 9, 0, 16, 28], [27, 9, 17, 2, 28], [27, 1, 18, 10, 28], [27, 19, 3, 10, 28], [27, 19, 11, 2, 28], [27, 5, 12, 20, 28], [27, 13, 4, 20, 28], [27, 13, 21, 6, 28], [27, 5, 22, 14, 28], [27, 23, 7, 14, 28], [27, 23, 15, 6, 28], [8, 16, 2, 29, 15], [1, 9, 17, 29, 6], [9, 17, 29, 6, 14], [0, 17, 29, 15, 7], [8, 0, 17, 29, 15], [1, 19, 11, 29, 6], [11, 29, 6, 20, 12], [19, 11, 29, 6, 20], [3, 11, 29, 21, 4], [11, 29, 21, 4, 12], [2, 29, 21, 13, 5], [10, 2, 29, 21, 13], [18, 10, 2, 29, 21], [18, 3, 11, 29, 21], [17, 29, 6, 14, 22], [17, 29, 15, 7, 22], [2, 29, 15, 23, 5], [16, 2, 29, 15, 23], [26, 8, 16, 2, 29], [26, 8, 0, 17, 29], [26, 1, 9, 17, 29], [26, 18, 10, 2, 29], [26, 18, 3, 11, 29], [26, 1, 19, 11, 29], [26, 12, 20, 6, 29], [26, 12, 4, 21, 29], [26, 5, 13, 21, 29], [26, 22, 14, 6, 29], [26, 22, 7, 15, 29], [26, 5, 23, 15, 29], [0, 16, 10, 30, 7], [0, 8, 18, 30, 7], [1, 18, 30, 14, 6], [9, 1, 18, 30, 14], [8, 18, 30, 7, 15], [9, 19, 3, 30, 14], [3, 30, 14, 20, 4], [19, 3, 30, 14, 20], [18, 30, 14, 6, 21], [18, 30, 7, 15, 21], [2, 10, 30, 22, 5], [3, 30, 22, 12, 4], [11, 3, 30, 22, 12], [10, 30, 22, 5, 13], [17, 2, 10, 30, 22], [17, 11, 3, 30, 22], [10, 30, 7, 23, 13], [16, 10, 30, 7, 23], [25, 0, 16, 10, 30], [25, 17, 2, 10, 30], [25, 17, 11, 3, 30], [25, 0, 8, 18, 30], [25, 9, 1, 18, 30], [25, 9, 19, 3, 30], [25, 4, 20, 14, 30], [25, 21, 6, 14, 30], [25, 21, 15, 7, 30], [25, 4, 12, 22, 30], [25, 13, 5, 22, 30], [25, 13, 23, 7, 30], [0, 17, 11, 31, 7], [8, 18, 3, 31, 15], [0, 9, 19, 31, 7], [9, 19, 31, 7, 14], [1, 19, 31, 15, 6], [8, 1, 19, 31, 15], [19, 31, 7, 14, 20], [19, 31, 15, 6, 20], [3, 31, 15, 21, 4], [18, 3, 31, 15, 21], [11, 31, 7, 22, 12], [17, 11, 31, 7, 22], [2, 11, 31, 23, 5], [11, 31, 23, 5, 12], [3, 31, 23, 13, 4], [10, 3, 31, 23, 13], [16, 10, 3, 31, 23], [16, 2, 11, 31, 23], [24, 16, 10, 3, 31], [24, 16, 2, 11, 31], [24, 0, 17, 11, 31], [24, 8, 18, 3, 31], [24, 8, 1, 19, 31], [24, 0, 9, 19, 31], [24, 20, 14, 7, 31], [24, 20, 6, 15, 31], [24, 4, 21, 15, 31], [24, 12, 22, 7, 31], [24, 12, 5, 23, 31], [24, 4, 13, 23, 31]]
def q2TypeOfList : List Nat := [0, 1, 1, 2, 1, 3, 3, 4, 1, 3, 3, 4, 2, 4, 4, 5]
def q2IsoOfList : List Nat := [0, 0, 4, 0, 1, 0, 3, 0, 5, 2, 6, 2, 1, 1, 3, 0]
def q2AutEdgePerms : List (List Nat) := [[0, 1, 2, 3], [2, 3, 0, 1], [0, 1, 3, 2], [3, 2, 0, 1], [1, 0, 2, 3], [2, 3, 1, 0], [1, 0, 3, 2], [3, 2, 1, 0]]
def q2ExtPerms : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [2, 3, 0, 1, 4, 6, 5, 7], [0, 1, 3, 2, 5, 4, 7, 6], [3, 2, 0, 1, 5, 7, 4, 6], [1, 0, 2, 3, 6, 7, 4, 5], [2, 3, 1, 0, 6, 4, 7, 5], [1, 0, 3, 2, 7, 6, 5, 4], [3, 2, 1, 0, 7, 5, 6, 4]]
def q2TypeSizes : List Nat := [231, 180, 148, 112, 60, 34]
def q2TypeGOffs : List Nat := [1, 232, 412, 560, 672, 732]
def extToGidxTables : List (List Nat) := [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 0, 0, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 0, 90, 91, 92, 0, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 0, 120, 121, 0, 0, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 0, 161, 162, 163, 164, 165, 166, 167, 0, 168, 169, 170, 171, 172, 173, 174, 0, 175, 176, 177, 178, 179, 180, 0, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 0, 194, 0, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 0, 206, 0, 207, 0, 208, 209, 210, 211, 212, 213, 214, 0, 215, 216, 217, 218, 219, 0, 220, 0, 221, 222, 223, 224, 225, 226, 227, 0, 228, 229, 230, 0, 231, 0, 0, 0], [232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 0, 0, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 0, 0, 276, 277, 278, 279, 280, 281, 0, 0, 282, 283, 0, 0, 0, 0, 0, 0, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 0, 311, 312, 0, 0, 313, 314, 315, 316, 317, 0, 318, 0, 319, 320, 0, 0, 321, 0, 0, 0, 322, 323, 324, 325, 326, 0, 0, 0, 327, 328, 0, 0, 0, 0, 0, 0, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 0, 0, 351, 0, 352, 0, 353, 0, 0, 0, 354, 355, 356, 357, 358, 359, 360, 0, 361, 362, 363, 364, 365, 366, 0, 0, 367, 368, 369, 370, 371, 372, 0, 0, 373, 0, 0, 0, 0, 0, 0, 0, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 0, 387, 0, 388, 389, 390, 391, 392, 393, 0, 0, 394, 0, 395, 0, 396, 0, 0, 0, 397, 398, 399, 400, 401, 0, 402, 0, 403, 404, 0, 0, 405, 0, 0, 0, 406, 407, 408, 409, 410, 0, 0, 0, 411, 0, 0, 0, 0, 0, 0, 0], [412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 0, 0, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 0, 0, 456, 457, 458, 459, 460, 461, 0, 0, 462, 463, 0, 0, 0, 0, 0, 0, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 0, 477, 0, 478, 479, 480, 481, 0, 0, 0, 0, 482, 483, 484, 0, 0, 0, 0, 0, 485, 486, 487, 488, 489, 0, 490, 0, 491, 492, 0, 0, 493, 0, 0, 0, 494, 495, 496, 497, 0, 0, 0, 0, 498, 499, 0, 0, 0, 0, 0, 0, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 0, 513, 0, 514, 515, 516, 517, 518, 519, 0, 0, 520, 0, 521, 0, 522, 0, 0, 0, 523, 524, 525, 526, 527, 528, 529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 530, 531, 532, 533, 534, 535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 536, 537, 538, 539, 540, 0, 541, 0, 542, 0, 543, 0, 0, 0, 0, 0, 544, 545, 546, 547, 0, 0, 0, 0, 548, 0, 549, 0, 0, 0, 0, 0, 550, 551, 552, 553, 554, 0, 555, 0, 0, 0, 0, 0, 0, 0, 0, 0, 556, 557, 558, 559, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 0, 587, 588, 0, 0, 589, 590, 591, 592, 593, 0, 594, 0, 595, 596, 0, 0, 597, 0, 0, 0, 598, 599, 600, 601, 602, 0, 0, 0, 603, 604, 0, 0, 0, 0, 0, 0, 605, 606, 607, 608, 609, 0, 610, 0, 611, 612, 0, 0, 613, 0, 0, 0, 614, 615, 616, 0, 617, 0, 618, 0, 619, 0, 0, 0, 620, 0, 0, 0, 621, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 622, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 0, 0, 645, 0, 646, 0, 647, 0, 0, 0, 648, 649, 650, 651, 652, 0, 653, 0, 0, 0, 0, 0, 0, 0, 0, 0, 654, 655, 656, 657, 658, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 659, 660, 0, 0, 661, 0, 0, 0, 662, 663, 0, 0, 664, 0, 0, 0, 665, 666, 0, 0, 667, 0, 0, 0, 668, 0, 0, 0, 669, 0, 0, 0, 670, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 671, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 0, 0, 694, 0, 695, 0, 696, 0, 0, 0, 697, 698, 699, 700, 701, 0, 702, 0, 0, 0, 0, 0, 0, 0, 0, 0, 703, 0, 704, 0, 705, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 706, 707, 708, 709, 710, 0, 711, 0, 712, 713, 0, 0, 714, 0, 0, 0, 715, 716, 717, 0, 0, 0, 0, 0, 718, 0, 0, 0, 0, 0, 0, 0, 719, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 721, 722, 723, 724, 725, 726, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 728, 729, 0, 0, 730, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 731, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 0, 749, 0, 0, 0, 0, 0, 750, 0, 751, 0, 0, 0, 0, 0, 752, 0, 753, 0, 754, 0, 755, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 756, 757, 0, 0, 0, 0, 0, 0, 758, 759, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 761, 762, 0, 0, 763, 764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def extToLocalTables : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 255, 255, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 255, 89, 90, 91, 255, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 255, 119, 120, 255, 255, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 255, 160, 161, 162, 163, 164, 165, 166, 255, 167, 168, 169, 170, 171, 172, 173, 255, 174, 175, 176, 177, 178, 179, 255, 255, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 255, 193, 255, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 255, 205, 255, 206, 255, 207, 208, 209, 210, 211, 212, 213, 255, 214, 215, 216, 217, 218, 255, 219, 255, 220, 221, 222, 223, 224, 225, 226, 255, 227, 228, 229, 255, 230, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 255, 255, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 255, 255, 44, 45, 46, 47, 48, 49, 255, 255, 50, 51, 255, 255, 255, 255, 255, 255, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 255, 79, 80, 255, 255, 81, 82, 83, 84, 85, 255, 86, 255, 87, 88, 255, 255, 89, 255, 255, 255, 90, 91, 92, 93, 94, 255, 255, 255, 95, 96, 255, 255, 255, 255, 255, 255, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 255, 255, 119, 255, 120, 255, 121, 255, 255, 255, 122, 123, 124, 125, 126, 127, 128, 255, 129, 130, 131, 132, 133, 134, 255, 255, 135, 136, 137, 138, 139, 140, 255, 255, 141, 255, 255, 255, 255, 255, 255, 255, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 255, 155, 255, 156, 157, 158, 159, 160, 161, 255, 255, 162, 255, 163, 255, 164, 255, 255, 255, 165, 166, 167, 168, 169, 255, 170, 255, 171, 172, 255, 255, 173, 255, 255, 255, 174, 175, 176, 177, 178, 255, 255, 255, 179, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 255, 255, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 255, 255, 44, 45, 46, 47, 48, 49, 255, 255, 50, 51, 255, 255, 255, 255, 255, 255, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 255, 65, 255, 66, 67, 68, 69, 255, 255, 255, 255, 70, 71, 72, 255, 255, 255, 255, 255, 73, 74, 75, 76, 77, 255, 78, 255, 79, 80, 255, 255, 81, 255, 255, 255, 82, 83, 84, 85, 255, 255, 255, 255, 86, 87, 255, 255, 255, 255, 255, 255, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 255, 101, 255, 102, 103, 104, 105, 106, 107, 255, 255, 108, 255, 109, 255, 110, 255, 255, 255, 111, 112, 113, 114, 115, 116, 117, 255, 255, 255, 255, 255, 255, 255, 255, 255, 118, 119, 120, 121, 122, 123, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 124, 125, 126, 127, 128, 255, 129, 255, 130, 255, 131, 255, 255, 255, 255, 255, 132, 133, 134, 135, 255, 255, 255, 255, 136, 255, 137, 255, 255, 255, 255, 255, 138, 139, 140, 141, 142, 255, 143, 255, 255, 255, 255, 255, 255, 255, 255, 255, 144, 145, 146, 147, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 255, 27, 28, 255, 255, 29, 30, 31, 32, 33, 255, 34, 255, 35, 36, 255, 255, 37, 255, 255, 255, 38, 39, 40, 41, 42, 255, 255, 255, 43, 44, 255, 255, 255, 255, 255, 255, 45, 46, 47, 48, 49, 255, 50, 255, 51, 52, 255, 255, 53, 255, 255, 255, 54, 55, 56, 255, 57, 255, 58, 255, 59, 255, 255, 255, 60, 255, 255, 255, 61, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 62, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 255, 255, 85, 255, 86, 255, 87, 255, 255, 255, 88, 89, 90, 91, 92, 255, 93, 255, 255, 255, 255, 255, 255, 255, 255, 255, 94, 95, 96, 97, 98, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 99, 100, 255, 255, 101, 255, 255, 255, 102, 103, 255, 255, 104, 255, 255, 255, 105, 106, 255, 255, 107, 255, 255, 255, 108, 255, 255, 255, 109, 255, 255, 255, 110, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 111, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 255, 255, 22, 255, 23, 255, 24, 255, 255, 255, 25, 26, 27, 28, 29, 255, 30, 255, 255, 255, 255, 255, 255, 255, 255, 255, 31, 255, 32, 255, 33, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 34, 35, 36, 37, 38, 255, 39, 255, 40, 41, 255, 255, 42, 255, 255, 255, 43, 44, 45, 255, 255, 255, 255, 255, 46, 255, 255, 255, 255, 255, 255, 255, 47, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 48, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 49, 50, 51, 52, 53, 54, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 55, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 56, 57, 255, 255, 58, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 59, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 255, 17, 255, 255, 255, 255, 255, 18, 255, 19, 255, 255, 255, 255, 255, 20, 255, 21, 255, 22, 255, 23, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 24, 25, 255, 255, 255, 255, 255, 255, 26, 27, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 28, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 29, 30, 255, 255, 31, 32, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 33, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]]

def allC6AtMostFour (m : Nat) : List (List Nat) -> Bool
  | [] => true
  | c :: rest => if Nat.ble (popcountList m c) 4 then allC6AtMostFour m rest else false

def isCleanQ3 (m : Nat) : Bool := allC6AtMostFour m q3C6EdgeLists
def q2TypeOf (m2 : Nat) : Nat := q2TypeOfList.getD m2 6
def q2IsoOf (m2 : Nat) : Nat := q2IsoOfList.getD m2 0
def extPerm (g em : Nat) : Nat := permMask em (q2ExtPerms.getD g [])
def q2Perm (g m2 : Nat) : Nat := permMask m2 (q2AutEdgePerms.getD g [])

def f2GlobalIdx (m2 em : Nat) : Nat :=
  let t := q2TypeOf m2
  if Nat.ble 6 t then 0 else (extToGidxTables.getD t []).getD (extPerm (q2IsoOf m2) em) 0

def f2LocalIdx (m2 em : Nat) : Nat :=
  let t := q2TypeOf m2
  if Nat.ble 6 t then 255 else (extToLocalTables.getD t []).getD (extPerm (q2IsoOf m2) em) 255

def sideContrib (m : Nat) : List (Nat × Nat) -> Nat
  | [] => 0
  | (src, dst) :: rest => Nat.add (Nat.mul (bit m src) (Nat.pow 2 dst)) (sideContrib m rest)

def scatterSideHi (m2 : Nat) : Nat := scatterBitsGo m2 0 [2, 3, 6, 7]

def buildQ4Mask (lo p hi : Nat) : Nat :=
  Nat.add (scatterBitsGo lo 0 loInQ4) (Nat.add (Nat.mul p 16777216) (scatterBitsGo hi 0 hiInQ4))

def hasAnyB5 (m4 : Nat) : List (List Nat) -> Bool
  | [] => false
  | es :: rest => if hasAllEdges m4 es then true else hasAnyB5 m4 rest

def listDotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDotInt xs ys

def m1Entry (f1Empty f1Edge : List (List Int)) (b extA extB : Nat) : Int :=
  if Nat.ble 8 extA then 0 else if Nat.ble 8 extB then 0 else
  let rows := if Nat.beq b 0 then f1Empty else f1Edge
  listDotInt (rows.getD extA []) (rows.getD extB [])

def q1ScoreQ3Go (f1Empty f1Edge : List (List Int)) (m : Nat) : List (Nat × List Nat × List Nat) -> Int
  | [] => 0
  | (eb, eA, eB) :: rest => m1Entry f1Empty f1Edge (bit m eb) (extractMask m eA) (extractMask m eB) + q1ScoreQ3Go f1Empty f1Edge m rest

def q1ScoreQ3 (f1Empty f1Edge : List (List Int)) (m : Nat) : Int := q1ScoreQ3Go f1Empty f1Edge m q3Q1Pairs

def q3BaseInt (f1Empty f1Edge : List (List Int)) (m : Nat) : Int := Int.ofNat (Nat.mul SCALE_S2 (popcountN 12 m)) + q1ScoreQ3 f1Empty f1Edge m

def q3U2SumGo (u2Tbl : List (List Int)) (m : Nat) : List (List Nat × List Nat) -> Int
  | [] => 0
  | (eQ2, eExt) :: rest =>
    let m2 := extractMask m eQ2
    (u2Tbl.getD (q2TypeOf m2) []).getD (f2LocalIdx m2 (extractMask m eExt)) 0 + q3U2SumGo u2Tbl m rest

def q3UbInt (f1Empty f1Edge : List (List Int)) (u2Tbl : List (List Int)) (m : Nat) : Int := q3BaseInt f1Empty f1Edge m + 4 * q3U2SumGo u2Tbl m q3FaceExtEdges

def q3FacesPackedGo (m : Nat) : Nat -> List (List Nat × List Nat) -> Nat
  | _, [] => 0
  | mult, (eQ2, eExt) :: rest => Nat.add (Nat.mul (f2GlobalIdx (extractMask m eQ2) (extractMask m eExt)) mult) (q3FacesPackedGo m (Nat.mul mult 1024) rest)

def q3FacesPacked (m : Nat) : Nat := q3FacesPackedGo m 1 q3FaceExtEdges

def getQ3Idx (t : ChunkTree) (m : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div m 64)) (Nat.pow 2048 (Nat.mod m 64))) 2048
def getQ3Ub (t : ChunkTree) (c : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div c 32)) (Nat.pow UB_BASE (Nat.mod c 32))) UB_BASE
def getQ3Base (t : ChunkTree) (c : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div c 32)) (Nat.pow UB_BASE (Nat.mod c 32))) UB_BASE
def getQ3Faces (t : ChunkTree) (c : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div c 32)) (Nat.pow FACE_BASE (Nat.mod c 32))) FACE_BASE
def getPolyAsc (t : ChunkTree) (g : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div g 12)) (Nat.pow VEC_BASE (Nat.mod g 12))) VEC_BASE
def getPolyDesc (t : ChunkTree) (g : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div g 12)) (Nat.pow VEC_BASE (Nat.mod g 12))) VEC_BASE
def getSumBiased (t : ChunkTree) (g : Nat) : Nat := Nat.mod (Nat.div (t.get (Nat.div g 12)) (Nat.pow SUM_BASE (Nat.mod g 12))) SUM_BASE

def kdotPartsFast (paT pdT sbT : ChunkTree) (ga gb : Nat) : Nat × Nat :=
  if Nat.beq ga 0 then (0, 0) else if Nat.beq gb 0 then (0, 0) else
  HypercubeC10Turan.KroneckerSDP.kdotSignedParts c10Spec ⟨getPolyAsc paT ga, 0, getSumBiased sbT ga⟩ ⟨0, getPolyDesc pdT gb, getSumBiased sbT gb⟩

def checkTightLeaf (paT pdT sbT q3BaseT q3FacesT : ChunkTree) (cXMin cXMax cYMin cYMax cZMin cZMax cLo cHi : Nat) : Bool :=
  let baseSum := Nat.add (getQ3Base q3BaseT cXMin) (Nat.add (getQ3Base q3BaseT cXMax) (Nat.add (getQ3Base q3BaseT cYMin) (Nat.add (getQ3Base q3BaseT cYMax) (Nat.add (getQ3Base q3BaseT cZMin) (Nat.add (getQ3Base q3BaseT cZMax) (Nat.add (getQ3Base q3BaseT cLo) (getQ3Base q3BaseT cHi)))))))
  let fl0 := getQ3Faces q3FacesT cXMin; let fl1 := getQ3Faces q3FacesT cXMax
  let fl2 := getQ3Faces q3FacesT cYMin; let fl3 := getQ3Faces q3FacesT cYMax
  let fl4 := getQ3Faces q3FacesT cZMin; let fl5 := getQ3Faces q3FacesT cZMax
  let flLo := getQ3Faces q3FacesT cLo; let flHi := getQ3Faces q3FacesT cHi
  let (p0, n0) := kdotPartsFast paT pdT sbT (Nat.mod fl0 1024) (Nat.mod fl2 1024)
  let (p1, n1) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl0 1024) 1024) (Nat.mod fl3 1024)
  let (p2, n2) := kdotPartsFast paT pdT sbT (Nat.mod fl1 1024) (Nat.mod (Nat.div fl2 1024) 1024)
  let (p3, n3) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl1 1024) 1024) (Nat.mod (Nat.div fl3 1024) 1024)
  let (p4, n4) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl0 1048576) 1024) (Nat.mod fl4 1024)
  let (p5, n5) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl0 1073741824) 1024) (Nat.mod fl5 1024)
  let (p6, n6) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl1 1048576) 1024) (Nat.mod (Nat.div fl4 1024) 1024)
  let (p7, n7) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl1 1073741824) 1024) (Nat.mod (Nat.div fl5 1024) 1024)
  let (p8, n8) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl0 1099511627776) 1024) (Nat.mod flLo 1024)
  let (p9, n9) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl0 1125899906842624) 1024) (Nat.mod flHi 1024)
  let (p10, n10) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl1 1099511627776) 1024) (Nat.mod (Nat.div flLo 1024) 1024)
  let (p11, n11) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl1 1125899906842624) 1024) (Nat.mod (Nat.div flHi 1024) 1024)
  let (p12, n12) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl2 1048576) 1024) (Nat.mod (Nat.div fl4 1048576) 1024)
  let (p13, n13) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl2 1073741824) 1024) (Nat.mod (Nat.div fl5 1048576) 1024)
  let (p14, n14) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl3 1048576) 1024) (Nat.mod (Nat.div fl4 1073741824) 1024)
  let (p15, n15) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl3 1073741824) 1024) (Nat.mod (Nat.div fl5 1073741824) 1024)
  let (p16, n16) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl2 1099511627776) 1024) (Nat.mod (Nat.div flLo 1048576) 1024)
  let (p17, n17) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl2 1125899906842624) 1024) (Nat.mod (Nat.div flHi 1048576) 1024)
  let (p18, n18) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl3 1099511627776) 1024) (Nat.mod (Nat.div flLo 1073741824) 1024)
  let (p19, n19) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl3 1125899906842624) 1024) (Nat.mod (Nat.div flHi 1073741824) 1024)
  let (p20, n20) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl4 1099511627776) 1024) (Nat.mod (Nat.div flLo 1099511627776) 1024)
  let (p21, n21) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl4 1125899906842624) 1024) (Nat.mod (Nat.div flHi 1099511627776) 1024)
  let (p22, n22) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl5 1099511627776) 1024) (Nat.mod (Nat.div flLo 1125899906842624) 1024)
  let (p23, n23) := kdotPartsFast paT pdT sbT (Nat.mod (Nat.div fl5 1125899906842624) 1024) (Nat.mod (Nat.div flHi 1125899906842624) 1024)
  let posSum := p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23
  let negSum := n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15 + n16 + n17 + n18 + n19 + n20 + n21 + n22 + n23
  Nat.ble (Nat.add baseSum (Nat.mul 4 posSum)) (Nat.add TARGET_NUM (Nat.mul 4 negSum))

structure HiEntry where
  cHi : Nat
  ubHi : Nat
  hiMask : Nat
  hXMin : Nat
  hXMax : Nat
  hYMin : Nat
  hYMax : Nat
  hZMin : Nat
  hZMax : Nat
  pXMin : Nat
  pXMax : Nat
  pYMin : Nat
  pYMax : Nat
  pZMin : Nat
  pZMax : Nat

structure PEntry where
  pMask : Nat
  bXMin : Nat
  bXMax : Nat
  bYMin : Nat
  bYMax : Nat
  bZMin : Nat
  bZMax : Nat
  vXMin : Nat
  vXMax : Nat
  vYMin : Nat
  vYMax : Nat
  vZMin : Nat
  vZMax : Nat

structure RootSpec where
  loMask : Nat
  cLo : Nat
  ubLo : Nat
  hiList : List HiEntry
  pList : List PEntry

def checkOnePair (paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT : ChunkTree) (loMask cLo ubLo : Nat) (pe : PEntry) (he : HiEntry) : Bool :=
  if Nat.beq (Nat.mod (Nat.div pe.vXMin he.pXMin) 2) 0 then true else
  if Nat.beq (Nat.mod (Nat.div pe.vXMax he.pXMax) 2) 0 then true else
  if Nat.beq (Nat.mod (Nat.div pe.vYMin he.pYMin) 2) 0 then true else
  if Nat.beq (Nat.mod (Nat.div pe.vYMax he.pYMax) 2) 0 then true else
  if Nat.beq (Nat.mod (Nat.div pe.vZMin he.pZMin) 2) 0 then true else
  if Nat.beq (Nat.mod (Nat.div pe.vZMax he.pZMax) 2) 0 then true else
  let cXMin := getQ3Idx q3IdxT (Nat.add pe.bXMin he.hXMin)
  if Nat.ble CLEAN_Q3_COUNT cXMin then true else
  let uXMin := getQ3Ub q3UbT cXMin
  if Nat.blt ubLo uXMin then true else
  let cXMax := getQ3Idx q3IdxT (Nat.add pe.bXMax he.hXMax)
  if Nat.ble CLEAN_Q3_COUNT cXMax then true else
  let uXMax := getQ3Ub q3UbT cXMax
  if Nat.blt ubLo uXMax then true else
  let cYMin := getQ3Idx q3IdxT (Nat.add pe.bYMin he.hYMin)
  if Nat.ble CLEAN_Q3_COUNT cYMin then true else
  let uYMin := getQ3Ub q3UbT cYMin
  if Nat.blt ubLo uYMin then true else
  let cYMax := getQ3Idx q3IdxT (Nat.add pe.bYMax he.hYMax)
  if Nat.ble CLEAN_Q3_COUNT cYMax then true else
  let uYMax := getQ3Ub q3UbT cYMax
  if Nat.blt ubLo uYMax then true else
  let cZMin := getQ3Idx q3IdxT (Nat.add pe.bZMin he.hZMin)
  if Nat.ble CLEAN_Q3_COUNT cZMin then true else
  let uZMin := getQ3Ub q3UbT cZMin
  if Nat.blt ubLo uZMin then true else
  let cZMax := getQ3Idx q3IdxT (Nat.add pe.bZMax he.hZMax)
  if Nat.ble CLEAN_Q3_COUNT cZMax then true else
  let uZMax := getQ3Ub q3UbT cZMax
  if Nat.blt ubLo uZMax then true else
  let totUb := Nat.add ubLo (Nat.add he.ubHi (Nat.add uXMin (Nat.add uXMax (Nat.add uYMin (Nat.add uYMax (Nat.add uZMin uZMax))))))
  if Nat.ble totUb TARGET_NUM then true
  else if checkTightLeaf paT pdT sbT q3BaseT q3FacesT cXMin cXMax cYMin cYMax cZMin cZMax cLo he.cHi then true
  else hasAnyB5 (buildQ4Mask loMask pe.pMask he.hiMask) q4B5EdgeLists

def checkAllHi (paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT : ChunkTree) (loMask cLo ubLo : Nat) (pe : PEntry) : List HiEntry -> Bool
  | [] => true
  | h :: hs => if checkOnePair paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT loMask cLo ubLo pe h then checkAllHi paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT loMask cLo ubLo pe hs else false

def checkAllP (paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT : ChunkTree) (loMask cLo ubLo : Nat) (his : List HiEntry) : List PEntry -> Bool
  | [] => true
  | p :: ps => if checkAllHi paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT loMask cLo ubLo p his then checkAllP paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT loMask cLo ubLo his ps else false

def checkRootSpec (paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT : ChunkTree) (rs : RootSpec) : Bool :=
  checkAllP paT pdT sbT q3IdxT q3UbT q3BaseT q3FacesT rs.loMask rs.cLo rs.ubLo rs.hiList rs.pList

structure U2CheckRow where
  idx : Nat
  gidx : Nat
  u2Val : Int
  packed : HypercubeC10Turan.KroneckerSDP.PackedVec

def checkU2Pair (r1 r2 : U2CheckRow) : Bool :=
  let dot := HypercubeC10Turan.KroneckerSDP.kdotSigned c10Spec r1.packed r2.packed
  decide (dot ≤ r1.u2Val + r2.u2Val) && (if Nat.beq r1.idx r2.idx then decide (dot ≤ Int.ofNat D2_INT) else true)

def mkU2RowsGo (compactRows : List Nat) (u2Vals : List Int) (gOff idx : Nat) : Nat -> List U2CheckRow
  | 0 => []
  | rem + 1 =>
    let g := Nat.add gOff idx
    ⟨idx, g, u2Vals.getD idx 0, HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec (compactRows.getD g 0) Q2_DIM⟩ :: mkU2RowsGo compactRows u2Vals gOff (Nat.add idx 1) rem

def checkQ3IdxRange (q3IdxT : ChunkTree) (cleanQ3Masks : List Nat) : Nat -> Nat -> Bool
  | 0, _ => true
  | rem + 1, m =>
    let idx := getQ3Idx q3IdxT m
    let ok := if isCleanQ3 m then Nat.blt idx CLEAN_Q3_COUNT && Nat.beq (cleanQ3Masks.getD idx 9999) m else Nat.ble CLEAN_Q3_COUNT idx
    if ok then checkQ3IdxRange q3IdxT cleanQ3Masks rem (Nat.add m 1) else false

def checkQ3TablesGo (f1Empty f1Edge : List (List Int)) (u2Tbl : List (List Int)) (q3BaseT q3UbT q3FacesT : ChunkTree) : Nat -> List Nat -> Bool
  | _, [] => true
  | c, m :: rest =>
    let okBase := decide (Int.ofNat (getQ3Base q3BaseT c) = q3BaseInt f1Empty f1Edge m)
    let okUb := decide (Int.ofNat (getQ3Ub q3UbT c) = q3UbInt f1Empty f1Edge u2Tbl m)
    let okFaces := Nat.beq (getQ3Faces q3FacesT c) (q3FacesPacked m)
    if okBase && okUb && okFaces then checkQ3TablesGo f1Empty f1Edge u2Tbl q3BaseT q3UbT q3FacesT (Nat.add c 1) rest else false

def checkPackedVecTblGo (paT pdT sbT : ChunkTree) : Nat -> List Nat -> Bool
  | _, [] => true
  | g, compact :: rest =>
    let pv := HypercubeC10Turan.KroneckerSDP.unpackRow c10Spec compact Q2_DIM
    if Nat.beq (getPolyAsc paT g) pv.polyAsc && Nat.beq (getPolyDesc pdT g) pv.polyDesc && Nat.beq (getSumBiased sbT g) pv.sumBiased then checkPackedVecTblGo paT pdT sbT (Nat.add g 1) rest else false

def checkZeroCompactRow (compactRows : List Nat) : Bool :=
  let c0 := compactRows.getD 0 0
  (List.finRange Q2_DIM).all fun k => decide (HypercubeC10Turan.KroneckerSDP.unpackEntry c10Spec c0 Q2_DIM k = 0)

def checkStabColCert (compactRows : List Nat) (t g : Nat) (colPerm : List Nat) (colSign : List Int) (cleanExtsT : List Nat) : Bool :=
  let permOk := (List.range Q2_DIM).all fun k => colPerm.contains k
  let signOk := colSign.length == Q2_DIM && colSign.all fun s => decide (s = 1 ∨ s = -1)
  if !(permOk && signOk && colPerm.length == Q2_DIM) then false else
  let gTbl := extToGidxTables.getD t []
  cleanExtsT.all fun em =>
    let c1 := compactRows.getD (gTbl.getD em 0) 0
    let c2 := compactRows.getD (gTbl.getD (extPerm g em) 0) 0
    (List.finRange Q2_DIM).all fun k =>
      let pk := colPerm.getD k.1 0
      if h : pk < Q2_DIM then decide (HypercubeC10Turan.KroneckerSDP.unpackEntry c10Spec c2 Q2_DIM k = colSign.getD k.1 0 * HypercubeC10Turan.KroneckerSDP.unpackEntry c10Spec c1 Q2_DIM ⟨pk, h⟩) else false

def swapExt3 (m : Nat) : Nat := Nat.add (Nat.mul (bit m 0) 2) (Nat.add (bit m 1) (Nat.mul (bit m 2) 4))

def checkF1InvAndDiag (f1Empty f1Edge : List (List Int)) : Bool :=
  let okLen := Nat.beq f1Empty.length 8 && Nat.beq f1Edge.length 8 && f1Empty.all (fun r => Nat.beq r.length Q1_DIM) && f1Edge.all (fun r => Nat.beq r.length Q1_DIM)
  let okDiag := (List.range 2).all fun b => (List.range 8).all fun a => decide (m1Entry f1Empty f1Edge b a a ≤ Int.ofNat D1_INT)
  let okInv := (List.range 2).all fun b => (List.range 8).all fun a => (List.range 8).all fun c => decide (m1Entry f1Empty f1Edge b (swapExt3 a) (swapExt3 c) = m1Entry f1Empty f1Edge b a c)
  okLen && okDiag && okInv

def checkPrunedRoots (q3IdxT q3UbT : ChunkTree) (canonQ3Masks survivingMasks : List Nat) : Bool :=
  canonQ3Masks.all fun m => if survivingMasks.contains m then true else Nat.ble (Nat.mul 8 (getQ3Ub q3UbT (getQ3Idx q3IdxT m))) TARGET_NUM

end HypercubeC10Turan
