import Init

namespace ThirteenPointGrid

abbrev Point := Int × Int

-- A projective image of the 3-by-3 grid and its four selected directions.
-- Homogeneous coordinates transform via (x,y,z) ↦ (420x,420y,x+2y+4z).
def grid : List Point :=
  [(-420, -420), (-140, 0), (-84, 84),
   (0, -210), (0, 0), (0, 70),
   (140, -140), (84, 0), (60, 60),
   (420, 0), (0, 210), (140, 140), (-420, 420)]

def onLine (a b p : Point) : Bool :=
  (p.1-a.1)*(b.2-a.2) == (p.2-a.2)*(b.1-a.1)

def lines (pts : List Point) : List (List Point) :=
  (pts.flatMap fun a => (pts.filter (fun b => a != b)).map
    fun b => pts.filter (onLine a b)).eraseDups

def rich : List (List Point) := (lines grid).filter (fun r => r.length == 4)

def deg (p : Point) : Nat := (rich.filter (fun r => r.contains p)).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem witness :
    grid.eraseDups.length = 13 ∧
    (lines grid).all (fun r => r.length ≤ 4) = true ∧
    rich.length = 9 ∧
    (grid.filter fun p => deg p == 4) = [(0, 0), (420, 0), (0, 210)] := by decide

end ThirteenPointGrid
#print axioms ThirteenPointGrid.witness
