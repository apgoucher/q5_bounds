import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportLayers
import Q5Bounds.Q5.Lower.Frontend.ForcingBearingStart

/-! # Common bounds in the two vacuous cases

A selector can contribute at θ only when η lies below θ. Both support
predicates are also automatic if a computation of Vθ is unavailable.
A typed use of an index already exhibits a member of that level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

open PinBuild
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem functionAt (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (functional (f 10)) 168 :=
  (Pin.fixed (a:=Five.graphMap f) (Five.graphFacts i).1).2

namespace Collect
variable {index : Bool}

def missing (θ : Fin n) := Force.N (ex (level θ.succ 0))

theorem renMissing (u : Fin n → Fin m) (θ : Fin n) :
    rename u (missing θ) = missing (u θ) := by
  simp only [missing,Force.N,rename,Line.rename_ex,renLevel]
  rfl

private theorem fail (h : Pf Γ .bot d) : Goal Γ Q (d+10) := by
  intro s
  apply (extra (Force.N Q) h).impI.classical.enlarge _ le_rfl
  simp only [price,depth,Force.K]; omega

theorem excluded {P : HF.Formula n} {l t : Nat}
    (sz : depth P ≤ 200) (small : depth Q ≤ 430)
    (a : Pf (P :: Γ) Q l) (b : Pf ((Force.N P) :: Γ) Q t) :
    Pf Γ Q (max (max l t) 2+20) := by
  have z : depth (orF P (Force.N P)) ≤ 430 := by
    change depth ((Force.N P).imp (Force.N P)) ≤ 430
    simp only [depth]; omega
  have r : Hit Γ (orF P (Force.N P)) 2 :=
    ⟨(done (get (u:=Force.N P) (d:=0) List.mem_cons_self)).imp z,z⟩
  exact pad (Decide.Graph.casesOr r small a b) (by omega)

private theorem noRank (h : Pf Γ (missing θ) 0) (y β : Fin n) :
    Pf Γ (rank y θ β) 128 := by
  let M := HF.Formula.mem 0 y.succ
  let P := inLevelF 0 θ.succ
  let u := Force.comp (added M Γ) (Joint.push _ P)
  have no := carry u h
  rw [renMissing] at no
  have mem : Pf (P :: M :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have bad := ap no (Decide.NameChild.existsLevel (x:=0) (t:=θ.succ) mem).pf
  exact pad ((fail (Q:=inLevelF 0 β.succ) bad).imp.imp.all
    (Order.Compose.small (supportSize false y θ β))) (by decide)

private theorem noUse (no : Pf Γ (missing θ) 0) (E : EqEnv Γ)
    (h : Hit Γ (raw y) 72) (q : Pf Γ (hasF y θ i x a) 0) :
    Pf Γ .bot 22000 := by
  have t := typeAtHas E h q
  exact pad (ap no (Decide.NameChild.existsLevel t.right.right.left.pf).pf) (by decide)

private theorem noIndex (no : Pf Γ (missing θ) 0) (E : EqEnv Γ)
    (h : Hit Γ (raw y) 72) (β : Fin n) : Pf Γ (idx y θ β) 23000 := by
  let P := hasF y.succ.succ.succ θ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let u := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have z := carry u no
  rw [renMissing] at z
  have bad := noUse (i:=2) (x:=1) (a:=0) z (E.map u) (h.shiftRaw u) (get List.mem_cons_self)
  exact pad ((fail (Q:=.mem 2 β.succ.succ.succ) bad).imp.all.all.all
    (Order.Compose.small (supportSize true y θ β))) (by decide)

theorem noLevel (k : SupportData Γ B D s η δ) (no : Pf Γ (missing θ) 0) :
    Covers Γ index B D η e θ β := by
  intro m Δ g u p y _ _ hy _
  have z := carry u no
  rw [renMissing] at z
  refine ⟨?_,Order.Compose.small (supportSize ..)⟩
  cases index
  · exact pad (noRank z y (g β)) (by decide)
  · let P := HF.Formula.mem y (g D)
    let R := raw y
    have old := rawOfMember (p:=y) (extra P (k.map u).target) (get List.mem_cons_self)
    have v := noIndex (y:=y) (extra R z) ((k.map u).laws.ground.equality.push R)
      ⟨get List.mem_cons_self,old.size⟩ (g β)
    exact pad (v.inlineProof (old.pf.inlineProof hy)) (by decide)

theorem noEarly (no : Pf Γ (Force.N (.mem η θ)) 0) :
    Covers Γ index B D η e θ β := by
  intro m Δ g u p y below _ _ _
  have bad := ap (carry u no) below
  have sz := Order.Compose.small (supportSize index y (g θ) (g β))
  exact ⟨pad (fail bad sz) (by decide),sz⟩

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
