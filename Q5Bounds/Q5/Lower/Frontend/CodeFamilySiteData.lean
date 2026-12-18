import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels
import Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder
import Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite

/-! # Names and levels needed by the construction of the check of all numbers

Open the last order witness and keep its own height t throughout. The
eight graph witnesses supply κ, the lower level L and the comparison
κ ∈ t. The first stage gives a level computation M at t. The number
set W is the witness of the graph's above-omega clause. Consume these
witnesses locally with the data below before returning to the site.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

structure Data (Γ : List (HF.Formula n)) (w : Site n) (W κ L t M : Fin n) : Prop where
  low : CheckRank.Frame Γ κ L
  high : CheckRank.Frame Γ t M
  small : Pf Γ (.mem W κ) 24
  rise : Pf Γ (.mem κ t) 24
  nums : Pf Γ (numbers W) 48
  carrier : Pf Γ (Order.describes carrierF w.carrier t) 0
  names : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) 0

theorem Data.map (h : Data Γ w W κ L t M) (i : Force.extend f Γ Δ) :
    Data Δ (w.map f) (f W) (f κ) (f L) (f t) (f M) := by
  have c := carry i h.carrier
  have b := carry i h.names
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨h.low.map i,h.high.map i,carry i h.small,carry i h.rise,
    carryNumbers i h.nums,c,b⟩

/-- A continuation holds after arbitrary extensions, including identification of slots. -/
def Use (Γ : List (HF.Formula n)) (w : Site n) (q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ W κ L t M, Data Δ (w.map f) W κ L t M → Pf Δ (rename f q) d

theorem Use.map (h : Use Γ w q d) (i : Force.extend f Γ Δ) :
    Use Δ (w.map f) (rename f q) d := by
  intro l Θ g j W κ L t M a
  rw [Line.rename_comp]
  exact h (comp i j) W κ L t M a

/-- The six fields which precede the choice of W and M. -/
structure Basis (Γ : List (HF.Formula n)) (w : Site n) (κ L t : Fin n) : Prop where
  ground : Ground Γ
  regular : Pf Γ (regularF κ) 8192
  levelAt : Pf Γ (level κ L) 8192
  last : Pf Γ (regularF t) 8192
  rise : Pf Γ (.mem κ t) 8192
  carrier : Pf Γ (Order.describes carrierF w.carrier t) 8192
  names : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) 8192

theorem Basis.map (h : Basis Γ w κ L t) (i : Force.extend f Γ Δ) :
    Basis Δ (w.map f) (f κ) (f L) (f t) := by
  have r := carry i h.regular
  have l := carry i h.levelAt
  have a := carry i h.last
  have c := carry i h.carrier
  have b := carry i h.names
  rw [renReg] at r a
  rw [renLevel] at l
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at c
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨h.ground.map i,r,l,a,carry i h.rise,c,b⟩

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- Supply the six derived fields simultaneously to the short hypotheses
of the rank calculations. Only the maximum of their heights is charged. -/
theorem Basis.run (h : Basis Γ w κ L t) (l : Pf Γ (level t M) 0)
    (i : Pf Γ (.mem W κ) 24) (num : Pf Γ (numbers W) 24)
    (body : Use Γ w q d) : Pf Γ q (8192+d) := by
  let A := regularF κ :: level κ L :: regularF t :: HF.Formula.mem κ t ::
    Order.describes carrierF w.carrier t :: rename (two w.names t) GraphKit.NameTests.nameSet :: Γ
  have incl : ∀ u ∈ Γ, u ∈ A := fun _ r => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ r)))))
  have j := Atoms.EqLogic.keep incl
  have k := h.ground.map j
  have data : Data A w W κ L t M := {
    low := ⟨k,get List.mem_cons_self,get (.tail _ List.mem_cons_self)⟩
    high := ⟨k,get (.tail _ (.tail _ List.mem_cons_self)),pad (l.weaken incl) (by decide)⟩
    small := i.weaken incl
    rise := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    nums := pad (num.weaken incl) (by decide)
    carrier := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    names := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))) }
  have r := body j W κ L t M data
  rw [renameId] at r
  apply r.supplyAll le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.regular
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.levelAt
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.last
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.rise
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.carrier
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h.names
  exact get hu

def above (κ : Fin n) := ex (andF (.mem 0 κ.succ) (numbers 0))

theorem Basis.withSets (h : Basis Γ w κ L t) (low : Pf Γ (above κ) 8192)
    (high : Pf Γ (ex (level t.succ 0)) 8192) (sm : price q + 64 ≤ K)
    (body : Use Γ w q d) : Pf Γ q (8192+d+96) := by
  let p := andF (.mem 0 κ.succ) (numbers 0)
  let q' := rename Fin.succ q
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  let A := p :: Γ.map (rename Fin.succ)
  let r := level t.succ.succ 0
  have j := Atoms.Mem.bind (Γ:=A) (a:=r)
  have cap : price (above κ) + 64 ≤ K := by
    have b := numbersDepth (0 : Fin (n+1))
    rw [price,above,depth_ex,depth_and,depth]
    unfold K
    omega
  have a : Pf A p 0 := get List.mem_cons_self
  have b : price p ≤ K := by
    rw [price,above,depth_ex] at cap
    unfold p price
    omega
  have u := ((h.map i).map j).run (M:=0) (W:=1) (get List.mem_cons_self)
    (carry j (a.left b)) (carryNumbers j (a.right b)) (Use.map (Use.map body i) j)
  have v := carry i high
  rw [Line.rename_ex,renLevel] at v
  have g : price (ex r) + 64 ≤ K := by
    have b := levelDepth t.succ.succ 0
    rw [price,depth_ex]
    unfold r K
    omega
  have size : price q' + 64 ≤ K := by
    unfold q'
    rw [price,depth_rename]
    exact sm
  have e := v.exE (q:=q') u g size
  exact pad (low.exE (q:=q) e cap sm) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
