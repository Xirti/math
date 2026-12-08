import Lean

namespace BergeFulkersonRound168

theorem frozenPentagonCutExceedsCapacity (r otherCrossings : Nat)
    (large : 3 ≤ r) (otherRows : 2*r-2 ≤ otherCrossings) :
    2*r+1 < 5+otherCrossings := by omega

theorem furtherRowsLeaveAtMostOne (released otherCrossings : Nat)
    (atLeastOne : 0 < released) (crossEveryRow : released-1 ≤ otherCrossings) :
    released-otherCrossings ≤ 1 := by omega

theorem fullReleaseWidthCongruence (r k width originalWidth : Nat)
    (prefixSize : k+3 = 2*r) (cutSum : width+k = 2*originalWidth)
    (degreeParity : originalWidth%2 = r%2) : width%4 = 3 := by omega

theorem smallDegreesOnlyWidthThree (r k width : Nat)
    (atMostFour : r ≤ 4) (prefixSize : k+3 = 2*r)
    (bounded : width ≤ k) (congruence : width%4 = 3) : width = 3 := by omega

abbrev Edge := Nat × Nat

def compactGraph : List Edge :=
  [(0,5),(0,22),(0,110),(1,2),(1,6),(1,23),(2,3),(2,7),(3,8),(3,112),
   (4,6),(4,7),(4,114),(5,7),(5,8),(6,8),(9,10),(9,14),(9,111),(10,11),
   (10,15),(11,16),(11,92),(12,17),(12,93),(12,113),(13,15),(13,16),(13,117),
   (14,16),(14,17),(15,17),(22,23),(22,114),(23,115),(92,93),(92,116),(93,117),
   (110,111),(110,113),(111,112),(112,113),(114,115),(115,116),(116,117)]

def compactVertices : List Nat := List.range 18 ++ [22,23,92,93] ++ (List.range 8).map (110+·)

def oldRows : List (List Nat) :=
  [[2,3,8,10,13,16,21,25,26,30,33,34,36,37,40],
   [1,4,7,9,12,14,18,19,24,28,29,31,34,36,39],
   [0,5,6,11,15,17,20,22,23,27,33,37,39,40,43]]

def replacements : List (List (List Nat)) :=
  [[[0,5,7,8,10,17,20,22,23,27,33,37,38,41,43],
    [1,3,9,12,13,15,16,21,25,26,30,34,35,38,44],
    [2,3,8,10,13,18,19,24,28,29,31,32,36,41,42],
    [2,4,6,11,14,16,21,25,26,30,32,35,40,42,44]],
   [[0,4,7,8,12,16,22,24,28,29,31,32,38,41,43],
    [2,4,6,11,14,18,19,23,26,29,32,35,41,42,44],
    [1,3,9,12,13,15,18,20,21,24,28,30,34,36,39],
    [1,5,7,9,10,14,17,19,25,27,31,35,38,42,44]],
   [[0,3,9,11,15,18,20,22,24,27,30,32,39,42,44],
    [2,4,6,11,14,17,19,25,27,31,32,35,40,42,44],
    [1,5,6,12,13,15,16,22,23,26,29,37,38,41,43],
    [0,5,7,8,10,17,20,21,23,28,33,35,38,41,43]]]

def perfectOnCompact (row : List Nat) : Bool :=
  row.all (· < compactGraph.length) && row.eraseDups == row &&
    compactVertices.all fun v =>
      (compactGraph.zipIdx.filter fun ((a,b),i) =>
        row.contains i && (a == v || b == v)).length == 1

def exactCompactCover (rows : List (List Nat)) : Bool :=
  rows.length == 6 && rows.all perfectOnCompact &&
    (List.range compactGraph.length).all fun i => (rows.filter (·.contains i)).length == 2

theorem aReleasedOldRowCanBeRefilledExactly :
    (replacements.zipIdx.all fun (freeRows,i) =>
      let keptRows := (oldRows.zipIdx.filter fun (_,j) => j != i).map Prod.fst
      exactCompactCover (keptRows ++ freeRows)) = true := by native_decide

end BergeFulkersonRound168
