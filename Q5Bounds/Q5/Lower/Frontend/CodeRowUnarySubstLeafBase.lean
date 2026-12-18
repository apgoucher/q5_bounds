import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstVariable

/-! # Stable replacement terms

Stability asks only for agreement on the free variables. A variable uses
this agreement directly. To compare two applications we project both
evaluation records to their argument, retaining their actual outputs.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Probe.Logic.Special.Alignment
  (free freeMap freeSize same sameMap sameSize sameIntro sameUse Application)
open Rejection.Probe.Logic.Refl (terms)

theorem stableAt (p : Pf Γ (stable U T a) d) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (h : Pf Γ (free T s t) e) :
    Pf Γ (same T s t a a) (max (max d e) 8192 + 10) := by
  have sz := stableSize U T a
  have p' := (p.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,rename] at p'
  have q := ap p' ls
  simp only [stable,depth] at sz
  have q' := (q.allE t).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]; omega))) le_rfl
  rw [Line.rename_comp,rename,rename,rename,freeMap,sameMap] at q'
  exact pad (ap (ap q' lt) h) (by omega)

theorem stableIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s t, Pf Δ (.mem s (g U)) 0 → Pf Δ (.mem t (g U)) 0 →
    Pf Δ (free (g T) s t) 0 → Pf Δ (same (g T) s t (g a) (g a)) d) :
    Pf Γ (stable U T a) (d+14) := by
  let P := HF.Formula.mem 0 U.succ
  let Q := HF.Formula.mem 0 U.succ.succ
  let R := free T.succ.succ 1 0
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have u := body e 1 0 (extra R (Strong.raise Q (get List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := freeSize T.succ.succ 1 0
  apply u.impI.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,R,depth,max_le_iff,sameSize,Strong.K]
  omega

theorem free (_scope : Force.extend f Rejection.seeded Γ) (_paid : Paid Γ additional)
    (ni : Pf Γ (number i) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c i) 0) :
    Pf Γ (stable (f (site 2)) (f (site 4)) c) (2^235) := by
  refine pad (stableIntro (d:=530) ?_) (by decide)
  intro m Δ g j s t _ _ h
  have w := (h.allE (g i)).enlarge (max_le le_rfl (fit
    ((freeSize (g (f (site 4))) s t).trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,Rejection.Probe.Logic.Special.Alignment.variableMap] at w
  have ni' := MP.numMap j ni
  have nc' := MP.numMap j nc
  have tag' := MP.Tag.mapTag j tag
  have u := ap w ni'
  have v := (u.allE (g c)).enlarge (max_le le_rfl (fit
    ((Rejection.Probe.Logic.Special.Alignment.varSize 1 (by decide) _ _ _ _).trans
      (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap] at v
  exact pad (ap (ap v nc') tag') (by decide)

theorem app (scope : Force.extend f Rejection.seeded Γ) (_paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (nc : Pf Γ (number c) 512) (np : Pf Γ (number p) 512)
    (tag : Pf Γ (tagged 2 c p) 0) (pr : Pf Γ (pairF a z p) 0)
    (zero : Pf Γ (empty z) 0) (ha : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0) :
    Pf Γ (stable (f (site 2)) (f (site 4)) c) (2^235) := by
  have tree : Application Γ c a := ⟨p,z,nc,na,np,tag,zero,pr⟩
  refine pad (stableIntro (d:=2^233) ?_) (by decide)
  intro m Δ g j s t ls lt h
  have a₀ := carry j ha
  rw [stableMap] at a₀
  have child := stableAt a₀ (pad ls (by decide)) (pad lt (by decide)) h
  refine pad (sameIntro (d:=2^232+10) ?_) (by decide)
  intro m' Θ g' j' u v lu rv
  have e := Force.comp j j'
  have ctx := Force.comp scope e
  have tr := carry j' child
  rw [sameMap] at tr
  have ls' : Pf Θ (.mem (g' s) ((g' ∘ g ∘ f) (site 2))) 8192 := pad (carry j' ls) (show 0 ≤ 8192 by decide)
  have lt' : Pf Θ (.mem (g' t) ((g' ∘ g ∘ f) (site 2))) 8192 := pad (carry j' lt) (show 0 ≤ 8192 by decide)
  have left := (tree.map e).out (lookupBase.map ctx) (decoderGround.map ctx)
    (terms ctx) ls' lu
  have right := (tree.map e).out (lookupBase.map ctx) (decoderGround.map ctx)
    (terms ctx) lt' rv
  exact pad (sameUse tr left right) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
