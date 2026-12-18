import Q5Bounds.Q5.Lower.Frontend.CodeBoundedWitness
import Q5Bounds.Q5.Lower.Frontend.CodeTotalInterface
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase
import Q5Bounds.Q5.Lower.Frontend.CodePermutationChoice

/-! # Common witness rules for image existence at a prescribed level -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

/-- Open a single value of the induction hypothesis with its level bound. -/
theorem byValue (h : Pf Γ (value G β x) (2^190)) (s : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (inLevelF y (f β)) 24 → Pf Δ (entry (f G) (f x) y) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max (2^190) d+48) := by
  refine Witness.use (e:=d) h ?_ (s.trans (by decide)) ?_
  · have b := valueSize G β x
    rw [value,depth_ex] at b
    omega
  intro m Δ f i y a
  exact go i y a.rank a.entryAt

/-- Introduce the image at precisely the level of the source. -/
theorem imageIntro (h : Pf Γ (inLevelF w ν) d) (r : Pf Γ (member t G T v w) e) :
    Pf Γ (image t G T ν v) (max d e+36) := by
  have a : Goal Γ (image t G T ν v) (max d e+36) := by
    refine Goal.witness w (d:=max d e+24) ?_
    rw [Line.rename_and,renIn,renMember]
    exact (done h).leftRight (done r)
  exact a ((imageSize ..).trans (by decide))

theorem byShape (A : HF.Formula n) (sa : depth A ≤ 200) (s : depth Q ≤ 430)
    (yes : Pf (A :: Γ) Q d) (no : Pf (Force.N A :: Γ) Q e) :
    Pf Γ Q (max 2 (max d e)+20) := by
  have w : depth (orF A (Force.N A)) ≤ 430 := by
    simp only [Switch.orDepth,depth]; omega
  have h : Pf Γ (orF A (Force.N A)) 2 :=
    (get (d:=0) (Γ:=Force.N A :: Γ) List.mem_cons_self).impI.enlarge
      (max_le le_rfl (Order.fits w)) le_rfl
  exact Graph.casesOr (A:=A) (B:=Force.N A) (Hit.mk h w) s yes no

theorem retainShape (E : EqEnv Γ) (x : Fin n) (h : Pf Γ (Force.N P) 0)
    (s : depth (orF Q (unchanged P x x)) ≤ 430) :
    Pf Γ (orF Q (unchanged P x x)) 28 := by
  have k : depth (unchanged P x x) ≤ 430 := by rw [Switch.orDepth] at s; omega
  have l : Pf Γ (unchanged P x x) 26 := (E.refl x).andI h (Order.fits k)
  exact Switch.right l s

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
