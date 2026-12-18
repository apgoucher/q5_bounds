import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAssemble
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderPositive
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderTags
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute

/-! # Reading the universal constructor from an accepted generalisation

A formula with a different head would give all eight witnesses of
the unary failure test. The scanner supplies a common bound for the
two trees and excludes that report at this very proof index.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval.RejectPath (badUnary)
open MP.Witness.Reach (Base)
open Strong (Pf get carry pad)
open Trail (Fits)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private unaryLocal from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v c a t y u d j b r s p w r₀ r₁ : Fin n}

theorem localFailure (A : Base Γ) (B : Bounded Γ L X i h k v)
    (data : LineData Γ X r₀ r₁ i h k v) (z : Fields Γ h v c a t y u d j b r s p w)
    (tag : Pf Γ (numeralF k 29) 0) (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Pf Γ (bad badUnary L Z X l D M i h k v) (2^239) := by
  let σ := pack v k h i M D l L Z X
  let τ := slots L Z X l D M i h k v c t u d j b p w
  have lim : loaded.Limit σ L :=
    ((((Trail.onPath L Z X l D M).push i 5).push h 6).push k 7).push v 8
  have sizes := z.limits A B.nl (AddSeed.pad data.head (by decide))
    (AddSeed.pad data.payload (by decide)) B.head B.payload
  have a := positive (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i) (k:=k)
    A data.head data.payload z
  have b := labels (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M) (i:=i) (h:=h) (v:=v)
    (c:=c) (u:=u) (d:=d) (j:=j) (b:=b) (p:=p) (w:=w) A data.label tag no
  have out := compare (f:=τ) a.1 a.2 b.1 b.2
  have test : Fits Γ (bad badUnary L Z X l D M i h k v) (2^239) := by
    rw [unaryShape]
    exact (eightAt (q:=checks) lim sizes out).pad (by decide)
  apply test
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have small := unaryLocal
  unfold Trail.Local at small
  exact (ready.bound σ badUnary).trans (by omega)

variable {f : Fin 17 → Fin n}

theorem conflict (scan : Shared) (e : Force.extend f seeded Γ)
    (z : Fields Γ (f 6) (f 4) c (f 10) t y u d j b r s p w)
    (tag : Pf Γ (numeralF (f 5) 29) 0) (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Pf Γ .bot (2^242) := by
  refine contradictUnary scan e ?_
  intro m Δ g k L Z l D M b data
  have a := carry k tag
  have v := carry k no
  rw [Line.rename_num] at a
  rw [rename,Line.rename_num,rename] at v
  exact localFailure (lookupBase.map (Force.comp e k)) b data (z.map k) a v

theorem tagOfChild (scan : Shared) (e : Force.extend f seeded Γ)
    (parent : Parts Γ t y (f 10)) (top : Parts Γ s w (f 4)) (child : Parts Γ j r s)
    (tag : Pf Γ (numeralF (f 5) 29) (2^224)) :
    Pf Γ (numeralF t 9) (2^242+2^232) := by
  let T := numeralF (f 5) 29
  let R := (numeralF t 9).imp .bot
  have extra := Force.comp (Force.addContext Γ T) (Force.addContext (T::Γ) R)
  have bad : Pf (R::T::Γ) .bot (2^242+2^231) := by
    refine openFields (Force.comp e extra) (parent.map extra) (top.map extra) (child.map extra) ?_
    intro m Δ g i c u d b p z
    have ta : Pf (R::T::Γ) T 0 := get (.tail _ List.mem_cons_self)
    have no : Pf (R::T::Γ) R 0 := get List.mem_cons_self
    have h := carry i ta
    have v := carry i no
    unfold T at h
    unfold R at v
    rw [Line.rename_num] at h
    rw [rename,Line.rename_num,rename] at v
    exact conflict scan (Force.comp (Force.comp e extra) i) z h v
  have yes : Pf (T::Γ) (numeralF t 9) (2^242+2^231+10) := by
    apply bad.impI.classical.enlarge _ (by decide)
    have sm := Recognize.numeralSize (show 9 ≤ 30 by decide) t
    simp only [R,price,depth,Strong.K]
    omega
  exact pad (yes.inlineProof tag) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
