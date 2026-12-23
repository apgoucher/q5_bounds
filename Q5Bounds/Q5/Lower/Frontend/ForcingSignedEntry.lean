import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin

/-! A graph entry is an ordered pair in one of the computed sets. Its two components retain their current names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Decide.Graph (orderedEq changePair)
variable {w v t p a b : Fin n}

/-- Two pair decompositions at the same point recover the same fields. -/
theorem pieces (E : EqEnv Γ) (a : Pf Γ (ordered x y w) d) (b : Pf Γ (ordered A B w) h) :
    Pf Γ (.eq x A) (d+(h+496)) ∧ Pf Γ (.eq y B) (d+(h+496)) := by
  let P := ordered x y w
  let Q := ordered A B w
  have u := ((E.push P).push Q).injective (x:=x) (y:=y) (u:=A) (v:=B) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨(u.1.inlineProof (extra _ b)).inlineProof a,
    (u.2.inlineProof (extra _ b)).inlineProof a⟩

theorem nested (E : EqEnv Γ) (a : Pf Γ (ordered x y p) 24)
    (b : Pf Γ (ordered A B t) 24)
    (c : Pf Γ (ordered p z w) 24) (l : Pf Γ (ordered t v w) 48) :
    Pf Γ (.eq A x) 1800 ∧ Pf Γ (.eq B y) 1800 ∧ Pf Γ (.eq z v) 1800 := by
  have h := pieces E l c
  let P := HF.Formula.eq t p
  have b' := (changePair (x:=A) (y:=B) (p:=p) (t:=t) (E.push P)
    (extra P b) (get List.mem_cons_self)).inlineProof h.1
  have u := pieces E b' a
  exact ⟨Force.pad u.1 (by decide),Force.pad u.2 (by decide),Force.pad (E.symm h.2) (by decide)⟩

theorem writeEntry (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output i U A B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k)
    (give : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (ordered (f x) (f y) w) 0 →
        Pf Δ (payload (formula i) w (f U) (f A) (f B)) (k+1024)) :
    Pf Γ (entry R x y) (k+2048) := by
  let P := ordered x.succ y.succ 0
  have j := added P Γ
  have o : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have inside := (a.map j).pair (x:=x.succ) (y:=y.succ) (z:=0)
    (carry j low) (carry j ly) (Force.pad o (by decide))
  have law' := carry j law
  rw [outputMap] at law'
  have out := Force.ap (atValue law' inside).read (give j 0 o)
  have z : Goal (P :: Γ.map (rename Fin.succ)) (entry R.succ x.succ y.succ)
      (max 0 (max (k+33+120) (k+1024)+1)+24+12) :=
    Goal.witness 0 ((done o).leftRight (done out))
  exact Force.pad ((Order.makePairs pair x y).exE (q:=entry R x y)
    (z (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem readEntry (law : Pf Γ (output i U A B R) 0) (j : Pf Γ (entry R x z) 144)
    (take : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (ordered (f x) (f z) w) 24 →
        Hit Δ (payload (formula i) w (f U) (f A) (f B)) 144 →
        Pf Δ (.eq (f z) (f y)) d) :
    Pf Γ (.eq z y) (d+256) := by
  let P := andF (ordered x.succ z.succ 0) (.mem 0 R.succ)
  let g := added P Γ
  have l := carry g law
  rw [outputMap] at l
  have h := (Hit.mk j (of_decide_eq_true rfl)).opened
  have r := ((outputAt l 0).left.ap h.right.pf).right
  exact Force.pad (j.exE (q:=.eq z y) (take g 0 h.left.pf (r.pad (by decide)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem constReads (a : Absolute.Box Γ U k) (pair : Order.pairLaw n ∈ Γ)
    (law : Pf Γ (output .const U y B R) 0) (low : Pf Γ (.mem x U) k)
    (ly : Pf Γ (.mem y U) k) : Reads Γ R x y (k+2^16) := by
  constructor
  · refine Force.pad (writeEntry a pair law low ly ?_) (by omega)
    intro m Δ g j w o
    have z : Goal Δ (ex (ordered 0 (g y).succ w.succ)) 12 := Goal.witness (g x) (done o)
    exact Force.pad (z (of_decide_eq_true rfl)) (by omega)
  · intro m Δ g j t h
    have l := carry j law
    rw [outputMap] at l
    refine Force.pad (readEntry (d:=900) (y:=g y) l h ?_) (by omega)
    intro k Θ f e w o b
    change Hit Θ (ex (ordered 0 (f (g y)).succ w.succ)) 144 at b
    let u := added (ordered 0 (f (g y)).succ w.succ) Θ
    have p := pieces (a.eqs.map (Force.comp j (Force.comp e u)))
      (x:=(f (g x)).succ) (y:=(f t).succ) (w:=w.succ) (A:=0) (B:=(f (g y)).succ)
      (carry u o) b.opened.pf
    exact Force.pad (b.elim (p:=.eq (f t) (f (g y))) (done p.2) (of_decide_eq_true rfl)) (by decide)

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
