import Q5Bounds.Q5.Lower.Frontend.CodeJointExact

/-! # One allocation suffices for all five parameters of Separation

The construction of the selected name may extend the ground proof
context. The candidate slot and its new membership law are used
together under precisely this extension. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {σ : Fin 4 → Fin n} {f : Fin n → Fin m} {P : HF.Formula 5}
attribute [local irreducible] Force.tr

abbrev tail (τ : Fin 5 → Fin n) (i : Fin 4) := τ i.succ

def Offers (Γ : List (HF.Formula n)) (w : Site n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (w.map f) (τ i)) 512) →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ h, Pf Θ (named ((w.map f).map g) h) (2^230) →
      Filtered Θ ((w.map f).map g) (g (τ 0)) h (g ∘ tail τ) P →
      Pf Θ .bot (49*T)) → Pf Δ .bot (55*T)

private theorem witness (τ : Fin 5 → Fin n) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w p) 512)
    (a : Filtered Γ w (τ 0) h (tail τ) P) (l : ∀ i, Pf Γ (named w (τ i)) 512)
    (live : Pf Γ (named w h) 512) :
    Pf Γ (tr w p (Fin.cases h τ) (.all (iffAt P))) (48*T) := by
  have b := smallIff s
  apply pad (forallI (d:=47*T) (by simp only [depth,B]; omega) ?_) (by decide)
  intro m Δ f i x lx
  refine exactAt _ (A.map i) (C.map i) s (carryValid i v) (a.map i) ?_
  exact Fin.cases lx (Fin.cases (Foundation.carryName i live)
    (fun t => Foundation.carryName i (l t)))

private theorem refute (τ : Fin 5 → Fin n) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (v : Pf Γ (Force.valid w p) 512)
    (a : Filtered Γ w (τ 0) h (tail τ) P) (l : ∀ i, Pf Γ (named w (τ i)) 512)
    (live : Pf Γ (named w h) (2^230))
    (no : Pf Γ (tr w p τ (.all (N (.all (iffAt P))))) 512) : Pf Γ .bot (49*T) := by
  let z := named w h
  have i := addContext Γ z
  have g : Pf (z :: Γ) (named w h) 512 := get List.mem_cons_self
  have e := witness τ (A.map i) (C.map i) s (Order.extra z v) (a.map i)
    (fun t => Order.extra z (l t)) g
  have small := smallIff s
  have cap : depth (N (.all (iffAt P))) ≤ B + 3 := by
    simp only [depth,B]; omega
  have denial := Force.allE (w:=w) (p:=p) (σ:=τ) (u:=N (.all (iffAt P)))
    (by rw [depth]; omega) (Order.extra z no) g
  have r := Force.mp (a:=.all (iffAt P)) (b:=.bot) (e:=48*T) (cap.trans (by omega))
    denial (Order.extra z (pad v (by decide)))
    (Order.extra z (pad (Force.self A.order (pad v (by decide))) (by decide))) e
  unfold Force.tr at r
  change Pf (z :: Γ) .bot _ at r
  exact pad (r.inlineProof live) (by decide)

/-- Validity of the condition is supplied when a denial of the existential
is opened, so the parameter block itself needs only liveness. -/
theorem Offers.atFive (o : Offers Γ w P) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (i : Force.extend f Γ Δ) (τ : Fin 5 → Fin m)
    (l : ∀ i, Pf Δ (named (w.map f) (τ i)) 512) (q : Fin m) :
    Pf Δ (tr (w.map f) q τ (result P)) (55*T+10) := by
  have b := smallResult s
  apply belowI (a:=.all (N (.all (iffAt P)))) (b:=.bot) (d:=55*T)
    (show depth (result P) ≤ B+4 by unfold B; omega)
  intro r Θ g j u v _ no
  unfold tr
  apply o (comp i j) (g ∘ τ) (fun t => Foundation.carryName j (l t))
  intro k Λ b z c live a
  have e := comp j z
  have va := carryValid z v
  have neg := carryTr z no
  have ls := fun t => Foundation.carryName e (l t)
  exact refute (b ∘ (g ∘ τ)) (A.map (comp i e)) (C.map (comp i e)) s va a ls live neg

theorem Offers.separate (o : Offers Γ w P) (A : Foundation.Data Γ w)
    (C : NameClosure Γ w) (s : depth P ≤ 9000) :
    AtEach Γ w (RawSeparate.sepF P) (60*T) := by
  intro m Δ f i q _
  have room := smallResult s
  apply pad (d:=55*T+40) _ (by decide)
  unfold RawSeparate.sepF Atoms.Equation.closeFive
  apply forallI (u:=(.all (.all (.all (.all (result P)))))) (d:=55*T+34)
    (by simp only [depth,B]; omega)
  intro m1 Δ1 f1 i1 x1 l1
  apply forallI (u:=(.all (.all (.all (result P))))) (d:=55*T+28)
    (by simp only [depth,B]; omega)
  intro m2 Δ2 f2 i2 x2 l2
  apply forallI (u:=(.all (.all (result P)))) (d:=55*T+22)
    (by simp only [depth,B]; omega)
  intro m3 Δ3 f3 i3 x3 l3
  apply forallI (u:=(.all (result P))) (d:=55*T+16)
    (by simp only [depth,B]; omega)
  intro m4 Δ4 f4 i4 x4 l4
  apply forallI (u:=(result P)) (d:=55*T+10)
    (by simp only [depth,B]; omega)
  intro m5 Δ5 f5 i5 x5 l5
  apply o.atFive A C s (comp (comp (comp (comp (comp i i1) i2) i3) i4) i5)
  refine Fin.cases l5 (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))))
  · exact carry i5 l4
  · exact carry (comp i4 i5) l3
  · exact carry (comp (comp i3 i4) i5) l2
  · exact carry (comp (comp (comp i2 i3) i4) i5) l1

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end
