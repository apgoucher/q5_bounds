import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphLookup
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationTotal
import Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueInduction
import Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # Every checked child of a number occurs in the separated graph

Specialize coverage at x to obtain x ⊆ W. Thus each b in x belongs
to W and has its own domain test by another specialization. That
test gives a check in L and uniqueness at b. Comparing its witness
with the child from an arbitrary good graph proves that this child
is in L. Reinsert the child in the separated graph. The two uses of
coverage are combined by modus ponens, so the leading height cost
is paid only once. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Force CheckSeparation
open Order.Compose (Hit Goal done)
open private Line.rename_number Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] checkAt

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M W L G x y b g : Fin n}

abbrev C : Nat := 2^243+2^225

theorem domainOf (nums : Pf Γ (numbers W) 512) (cov : Pf Γ (covered W L) C)
    (xw : Pf Γ (.mem x W) d) : Hit Γ (domain W L x) (max C d + 8) := by
  have a := Hit.mk nums (show depth (numbers W) ≤ 430 from of_decide_eq_true rfl)
  have t := a.atSlot x
  rw [Line.rename_and,rename,Line.rename_number] at t
  have num := t.left.ap xw
  have v := (Hit.mk cov ((coveredDepth ..).le.trans (by decide))).atSlot x
  rw [rename,Line.rename_number,renDomain] at v
  exact (v.ap num.pf).pad (by unfold C; omega)

theorem childInW (nums : Pf Γ (numbers W) 512) (cov : Pf Γ (covered W L) C)
    (xw : Pf Γ (.mem x W) 2100) (bx : Pf Γ (.mem b x) 24) :
    Pf Γ (.mem b W) (C+36) := by
  have h := (domainOf nums cov xw).left.atSlot b
  exact pad (ap h.pf bx) (by decide)

theorem inLevelOf (E : Order.EqEnv Γ) (a : Hit Γ (domain W L x) d)
    (chk : Pf Γ (checkAt y x) 512) : Pf Γ (.mem y L) (max d 512 + 140) := by
  let P := andF (.mem 0 L.succ) (checkAt 0 x.succ)
  have i := Order.added P Γ
  have existsCheck := a.right.left
  have claim := carry i a.right.right.left.pf
  rw [renUnique] at claim
  have h := existsCheck.opened
  have eq := CheckUnique.useClaim claim (pad h.right.pf (by decide)) (carryCheck i chk)
  have E' := E.map i
  have m := ap (E'.mem eq (E'.refl L.succ)) h.left.pf
  exact pad (existsCheck.pf.exE (q:=.mem y L) m (Order.room existsCheck.size)
    (of_decide_eq_true rfl)) (by omega)

structure Data (Γ : List (HF.Formula n)) (M W L G : Fin n) : Prop where
  eq : Order.EqEnv Γ
  pair : Order.pairLaw n ∈ Γ
  bound : PairBound Γ M W L
  desc : Pf Γ (describe .graph M W L G) 0
  nums : Pf Γ (numbers W) 512
  cov : Pf Γ (covered W L) C

theorem Data.map (a : Data Γ M W L G) (i : Force.extend f Γ Δ) :
    Data Δ (f M) (f W) (f L) (f G) := by
  have c := carry i a.cov
  rw [renCovered] at c
  exact ⟨a.eq.map i,i _ a.pair,PairBound.map a.bound i,
    carryDescription i a.desc,carryNumbers i a.nums,c⟩

theorem Data.child (a : Data Γ M W L G) (xw : Pf Γ (.mem x W) 2100)
    (bx : Pf Γ (.mem b x) 24) (o : Pf Γ (Graph.good g) 24)
    (r : Pf Γ (entry g b y) 24) : Pf Γ (entry G b y) (C+512) := by
  have bw := childInW a.nums a.cov xw bx
  have h := domainOf a.nums a.cov bw
  have chk := Graph.childCheck o r
  have yl := inLevelOf a.eq h chk
  exact pad (insert (d:=C+200) a.pair a.bound a.desc (pad bw (by decide))
    (pad yl (by decide)) (pad chk (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
