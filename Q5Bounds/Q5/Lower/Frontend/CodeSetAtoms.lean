import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepare

/-! # Six set deductions for the atomic forcing laws

The four fresh variables in front of the verifier slots range freely.
Transitivity uses the first three as conditions. The atomic tests use
slots 0 and 1 for conditions and slots 2 and 3 for the two name operands.
Substitution allows any of these values to coincide.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open CodeInduction
open Force (Site Pf valid edge tr N T)
open SetArithmetic (two rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Atoms

def old (i : Fin 12) : Fin 16 := i.succ.succ.succ.succ

def context (Ω : List (HF.Formula 1)) : List (HF.Formula 16) :=
  (Prepare.site :: raised Ω).map (rename old)

def site : Site 16 := (⟨1,2,3⟩ : Site 12).map old

def reflexivity : HF.Formula 16 := (valid site 0).imp (edge site 0 0)

def transitivity : HF.Formula 16 :=
  (valid site 0).imp ((valid site 1).imp ((valid site 2).imp
    ((edge site 2 1).imp ((edge site 1 0).imp (edge site 2 0)))))

def descent (a : HF.Formula 2) : HF.Formula 16 :=
  (valid site 0).imp ((valid site 1).imp ((edge site 1 0).imp
    ((tr site 0 (two 2 3) a).imp (tr site 1 (two 2 3) a))))

def regularity (a : HF.Formula 2) : HF.Formula 16 :=
  (valid site 0).imp ((tr site 0 (two 2 3) (N (N a))).imp (tr site 0 (two 2 3) a))

end Atoms

open Atoms (context reflexivity transitivity descent regularity)

/-- All six premises have the same finite context and the same cost. -/
structure Atoms (Ω : List (HF.Formula 1)) : Prop where
  refl : Pf (context Ω) reflexivity T
  trans : Pf (context Ω) transitivity T
  downEq : Pf (context Ω) (descent (.eq 0 1)) T
  downMem : Pf (context Ω) (descent (.mem 0 1)) T
  regularEq : Pf (context Ω) (regularity (.eq 0 1)) T
  regularMem : Pf (context Ω) (regularity (.mem 0 1)) T

namespace Atoms

variable {Ω : List (HF.Formula 1)} {m r : Nat} {Δ : List (HF.Formula m)}
  {f : Fin 12 → Fin m} {a : HF.Formula 2}

private def fill (f : Fin 12 → Fin m) (p q x y : Fin m) : Fin 16 → Fin m :=
  Fin.cases p (Fin.cases q (Fin.cases x (Fin.cases y f)))

private theorem extension (h : Force.extend f (Prepare.site :: raised Ω) Δ)
    (p q x y : Fin m) : Force.extend (fill f p q x y) (context Ω) Δ := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  rw [Line.rename_comp]
  exact h u hu

private theorem downAt (h : Force.extend f (Prepare.site :: raised Ω) Δ)
    (d : Pf (context Ω) (descent a) T) (p q x y : Fin m) :
    let w := (⟨1,2,3⟩ : Site 12).map f
    Pf Δ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((tr w p (two x y) a).imp (tr w q (two x y) a))))) T := by
  have t := Force.carry (extension h p q x y) d
  simp only [descent,rename,tr,Line.Ground.renameTranslate,SetArithmetic.two_map] at t
  exact t

private theorem regularAt (h : Force.extend f (Prepare.site :: raised Ω) Δ)
    (d : Pf (context Ω) (regularity a) T) (p x y : Fin m) :
    let w := (⟨1,2,3⟩ : Site 12).map f
    Pf Δ ((valid w p).imp ((tr w p (two x y) (N (N a))).imp (tr w p (two x y) a))) T := by
  have t := Force.carry (extension h p p x y) d
  simp only [regularity,rename,tr,Line.Ground.renameTranslate,SetArithmetic.two_map] at t
  exact t

theorem laws (A : Atoms Ω) : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩ := by
  intro m Δ f h
  constructor
  · intro p
    exact Force.carry (extension h p p p p) A.refl
  · intro p q u
    exact Force.carry (extension h p q u u) A.trans
  · intro r a atom p q σ
    cases atom with
    | eq i j => exact downAt h A.downEq p q (σ i) (σ j)
    | mem i j => exact downAt h A.downMem p q (σ i) (σ j)
  · intro r a atom p σ
    cases atom with
    | eq i j => exact regularAt h A.regularEq p (σ i) (σ j)
    | mem i j => exact regularAt h A.regularMem p (σ i) (σ j)

theorem ofLaws (h : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) : Atoms Ω := by
  have t : Force.Local (context Ω) site :=
    h (f:=old) (Δ:=context Ω) fun _ hu => List.mem_map_of_mem hu
  exact ⟨t.refl 0,t.trans 0 1 2,
    t.down (.eq 0 1) 0 1 (two 2 3),t.down (.mem 0 1) 0 1 (two 2 3),
    t.regular (.eq 0 1) 0 (two 2 3),t.regular (.mem 0 1) 0 (two 2 3)⟩

theorem iff_laws : Atoms Ω ↔ Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩ :=
  ⟨laws,ofLaws⟩

end Atoms
end Q5Bounds.Frontend.SetProof
end
