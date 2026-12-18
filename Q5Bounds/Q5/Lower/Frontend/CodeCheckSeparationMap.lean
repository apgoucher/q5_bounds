import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData

/-! # Specializing a closed filter in an extended set context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Atoms.Equation (Closed fiveAt closeFive)
variable {k : Filter}

theorem renTag (f : Fin n → Fin m) (y p : Fin n) :
    rename f (Graph.tag y p) = Graph.tag (f y) (f p) := rfl

theorem renUnique (f : Fin n → Fin m) (x : Fin n) :
    rename f (uniqueAt x) = uniqueAt (f x) := by
  simp only [uniqueAt,rename,renCheck]; rfl

theorem renHasCheck (f : Fin n → Fin m) (L x : Fin n) :
    rename f (hasCheck L x) = hasCheck (f L) (f x) := by
  rw [hasCheck,Line.rename_ex,Line.rename_and,renCheck]; rfl

theorem renDomain (f : Fin n → Fin m) (W L x : Fin n) :
    rename f (domain W L x) = domain (f W) (f L) (f x) := by
  simp only [domain,Line.rename_and,renHasCheck,renUnique,uniqueBelow,rename]; rfl

theorem renPairAt (f : Fin n → Fin m) (L x p : Fin n) :
    rename f (pairAt L x p) = pairAt (f L) (f x) (f p) := by
  rw [pairAt,Line.rename_ex,Line.rename_and,Line.rename_and,renCheck,Graph.orderedEq]
  rfl

theorem renGraph (f : Fin n → Fin m) (W L p : Fin n) :
    rename f (graph W L p) = graph (f W) (f L) (f p) := by
  rw [graph,Line.rename_ex,Line.rename_and,renPairAt]; rfl

theorem renTagged (f : Fin n → Fin m) (S p : Fin n) :
    rename f (tagged S p) = tagged (f S) (f p) := by
  rw [tagged,Line.rename_ex,Line.rename_and,renTag]; rfl

theorem renTest (f : Fin n → Fin m) (k : Filter) (B C x : Fin n) :
    rename f (test k B C x) = test k (f B) (f C) (f x) := by
  cases k with
  | domain => exact renDomain ..
  | values => exact renChild ..
  | graph => exact renGraph ..
  | tags => exact renTagged ..

theorem renSelected (f : Fin n → Fin m) (k : Filter) (A B C x : Fin n) :
    rename f (selected k A B C x) = selected k (f A) (f B) (f C) (f x) := by
  rw [selected,Line.rename_and,renTest]; rfl

theorem renPoint (f : Fin n → Fin m) (k : Filter) (A B C H x : Fin n) :
    rename f (point k A B C H x) = point k (f A) (f B) (f C) (f H) (f x) := by
  simp only [point,Line.rename_and,rename,renSelected]

theorem renDescribe (f : Fin n → Fin m) (k : Filter) (A B C H : Fin n) :
    rename f (describe k A B C H) = describe k (f A) (f B) (f C) (f H) := by
  rw [describe,rename,renPoint]; rfl

theorem renSeparate (f : Fin n → Fin m) (k : Filter) (A B C : Fin n) :
    rename f (separate k A B C) = separate k (f A) (f B) (f C) := by
  rw [separate,Line.rename_ex,renDescribe]; rfl

theorem shape (k : Filter) : sentence k = closeFive (separate k 0 1 2) := by
  simp only [sentence,RawSeparate.sepF,predicate,renTest]
  rfl

theorem special (h : Closed Γ Ω) (a : closedAtInput (sentence k) ∈ Ω)
    (A B C : Fin n) : Pf Γ (separate k A B C) 10 := by
  rw [shape] at a
  have s := fiveAt h a ((sepDepth ..).trans (by decide)) A B C C C
  rw [renSeparate] at s
  exact s

theorem carryDescription (i : Force.extend f Γ Δ) (u : Pf Γ (describe k A B C H) d) :
    Pf Δ (describe k (f A) (f B) (f C) (f H)) d := by
  rw [← renDescribe]; exact Force.carry i u

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
end
