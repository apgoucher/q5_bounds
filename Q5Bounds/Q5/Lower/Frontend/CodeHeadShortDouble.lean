import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMix
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame

/-! # The two dense alternatives for a member of a forced doubleton

Use the forward implication at the point obtained from the doubleton.
A denial of the first equality there forces the second. The reverse
implication supplies both canonical memberships by atomic regularity.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
namespace Inject
open Normal
open private Normal.Double.point Normal.Double.send Normal.Double.receive
  Normal.Double.eitherAt Normal.Double.carryBelow
  from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem splitMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (mem : Pf Γ (memAt w p x z) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^240) →
        (Pf Δ (eqAt (w.map f) q (f x) (f u)) 512 ∨
         Pf Δ (eqAt (w.map f) q (f x) (f v)) 512) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d h) (max e (2^245))+120) := by
  let Θ := memAt w p x z :: Γ
  have j : Force.extend id Γ Θ := Force.addContext _ _
  have inc : ∀ φ ∈ Γ, φ ∈ Θ := fun _ h => .tail _ h
  have step : Pf Θ .bot (max d (max e (2^245))+100) := by
    refine pad (Normal.Double.point (e:=max e (2^245)+60) x (O.map j)
      (vp.weaken inc) (law.weaken inc) ?_) (by omega)
    intro m Δ f k q vq qp fw _
    have jk := comp j k
    have B := A.map jk
    have hp := carryValid jk vp
    have h0 : Pf Θ (memAt w p x z) 0 := get List.mem_cons_self
    have hx := lower B hp vq qp (carryMem k h0)
    have c := Normal.Double.send (w:=w.map f) vq (pad (ap ((O.map jk).refl q) vq) (by decide))
      fw (pad hx (by decide))
    have neg : Pf Δ (Decide.notEq (w.map f) q (f x) (f u)) (e+10) := by
      refine Decide.belowI (σ:=two (f x) (f u)) (a:=.eq 0 1) (b:=.bot) (by decide) ?_
      intro l Ξ g i r vr rq xu
      rw [SetArithmetic.two_map] at xu
      have hq := carryValid i vq
      have hpi := carryValid i hp
      have hqp := carryEdge i qp
      have rp := chainJoin (O.map (comp jk i)) hpi hq vr rq hqp
      exact go (comp jk i) r vr (pad rp (by decide)) (.inl xu)
    have xv : Pf Δ (eqAt (w.map f) q (f x) (f v)) (max (2^245) (max e (2^245)+10)+5) :=
      Force.mp (σ:=three (f x) (f u) (f v)) (a:=Force.N (.eq 0 1)) (b:=.eq 0 2)
        (e:=max e (2^245)+10) (by decide) c (pad vq (by omega))
        (pad (ap ((O.map jk).refl q) vq) (by omega)) (pad neg (by omega))
    have t := Force.addContext Δ (eqAt (w.map f) q (f x) (f v))
    have hv := carryValid t vq
    have ht := carryEdge t qp
    have out := go (comp jk t) q hv
      (pad ht (by decide)) (.inr (get List.mem_cons_self))
    apply (xv.cut out).enlarge _ (by omega)
    have b := Atoms.EqLogic.eqDepth (w.map f) q (f x) (f v)
    simp only [price,depth,K]; omega
  apply (mem.cut step).enlarge _ (by omega)
  have m0 : depth (memAt w p x z) ≤ 86 := Atoms.Mem.memDepth w p x z
  simp only [price,depth,K]; omega

theorem hasMember (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (which : x = u ∨ x = v) : Pf Γ (memAt w p x z) (max d (2^245)+500) := by
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+450) (σ:=two x z)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have l := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  refine pad (Normal.Double.point (e:=2^245+200) (f x) (O.map i) vq l ?_) (by omega)
  intro j Ξ g k s vs sq _ bw
  have ik := comp i k
  have B := A.map ik
  have yes : Pf Ξ (Normal.Double.eitherAt (w.map (g ∘ f)) s (g (f x)) (g (f u)) (g (f v)))
      (2^245+120) := by
    refine Decide.belowI (σ:=three (g (f x)) (g (f u)) (g (f v)))
      (a:=Force.N (.eq 0 1)) (b:=.eq 0 2) (d:=2^245+110) (by decide) ?_
    intro l Λ t a r vr rs denied
    rw [SetArithmetic.three_map] at denied ⊢
    have refl := ap ((B.map a).here.refl r (t (g (f x)))) vr
    rcases which with rfl | rfl
    · have bot := denyEq vr (ap ((O.map (comp ik a)).refl r) vr) denied refl
      let goal := eqAt ((w.map (g ∘ f)).map t) r (t (g (f x))) (t (g (f v)))
      change Pf Λ goal _
      apply (Order.extra (goal.imp .bot) bot).impI.classical.enlarge _ (by decide)
      have depth₀ := Atoms.EqLogic.eqDepth ((w.map (g ∘ f)).map t) r (t (g (f x))) (t (g (f v)))
      simp only [price,depth,K,goal]; omega
    · exact pad refl (by decide)
  have result := Normal.Double.receive (O.map ik) vs bw yes
  exact pad (denyMem vs sq (carryNotMem k no) result) (by decide)

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

