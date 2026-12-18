import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSpec

/-! # Decoding an entry of the bounded filter

An arbitrary ordered-pair proof for a row need not use the witnesses
from Separation. Injectivity restores both coordinates, followed by
substitution in the predicate at the retained label. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Prepared (openBlock shiftSlots)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {x y : Fin n}

def facts (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z r : Fin n) :=
  andF (doubleton r r z) (andF (Force.valid w r)
    (andF (Atoms.EqLogic.active w r t A) (tr w r (Fin.cases t ρ) P)))

def label (P : HF.Formula 5) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z : Fin n) :=
  ex (facts P (w.map Fin.succ) A.succ (Fin.succ ∘ ρ) t.succ z.succ 0)

theorem renFacts (f : Fin n → Fin m) :
    rename f (facts P w A ρ t z r) =
      facts P (w.map f) (f A) (f ∘ ρ) (f t) (f z) (f r) := by
  have e : f ∘ Fin.cases t ρ = Fin.cases (f t) (f ∘ ρ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [facts,Line.rename_and,Line.rename_and,Line.rename_and,tr,Line.Ground.renameTranslate,e]
  rw [facts,tr]
  unfold Atoms.EqLogic.active
  rfl

theorem renLabel (f : Fin n → Fin m) :
    rename f (label P w A ρ t z) = label P (w.map f) (f A) (f ∘ ρ) (f t) (f z) := by
  rw [label,Line.rename_ex,renFacts]
  rfl

theorem factsDepth (s : depth P ≤ 9000) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z r : Fin n) : depth (facts P w A ρ t z r) ≤ 36098 := by
  have a := rowDepth P w A ρ t t z r
  change depth (andF (VonNeumannArithmetic.ordered t z t) (facts P w A ρ t z r)) ≤ _ at a
  rw [depth_and] at a
  omega

theorem labelDepth (s : depth P ≤ 9000) (w : Site n) (A : Fin n) (ρ : Fin 4 → Fin n)
    (t z : Fin n) : depth (label P w A ρ t z) ≤ 36101 := by
  rw [label,depth_ex]
  exact Nat.add_le_add_right (factsDepth s ..) 3

private theorem move (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (a : Pf Γ (.eq x t) 600) (b : Pf Γ (.eq y z) 600)
    (l : Pf Γ (label P w A ρ x y) 36) : Pf Γ (label P w A ρ t z) 460000 := by
  let F := label P (w.map twice) (twice A) (twice ∘ ρ) 1 0
  let f : Fin (n+2) → Fin n := Fin.cases y (Fin.cases x id)
  let g : Fin (n+2) → Fin n := Fin.cases z (Fin.cases t id)
  have k : ∀ i, Pf Γ (.eq (f i) (g i)) 600 :=
    Fin.cases b (Fin.cases a (fun i => pad (E.refl i) (by decide)))
  have size : depth F ≤ 36101 := labelDepth s ..
  have u := E.substitute F (size.trans (by decide)) f g k
  dsimp only [F] at u
  rw [renLabel,renLabel] at u
  have v : Pf Γ ((label P w A ρ x y).imp (label P w A ρ t z)) (600+69+12*depth F) := u
  exact pad (ap v l) (by omega)

private theorem recover (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (o : Pf Γ (VonNeumannArithmetic.ordered t z j) 24)
    (k : Pf Γ (row P w A ρ j x y r) 0) : Pf Γ (label P w A ρ t z) 460000 := by
  have sz := roomForRow ((rowDepth P w A ρ j x y r).trans (by omega))
  let B := VonNeumannArithmetic.ordered x y j
  let C := VonNeumannArithmetic.ordered t z j
  have h : Pf Γ B 24 := k.left sz
  have u := ((E.push B).push C).injective (x:=x) (y:=y) (u:=t) (v:=z) (w:=j)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have a := (u.1.inlineProof (Order.extra _ o)).inlineProof h
  have b := (u.2.inlineProof (Order.extra _ o)).inlineProof h
  apply move E s (pad a (by decide)) (pad b (by decide))
  apply Deriv.exI r _ (roomForRow ((labelDepth s w A ρ x y).trans (by decide)))
  rw [renFacts]
  exact k.right sz

private theorem atOrdered (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (o : Pf Γ (VonNeumannArithmetic.ordered t z j) 24)
    (k : Pf Γ (test P w A ρ j) 100) : Pf Γ (label P w A ρ t z) 460147 := by
  let R := row P (w.map up) (up A) (up ∘ ρ) (up j) 2 1 0
  let D := R :: Γ.map (rename (shiftSlots n 3))
  have i : Force.extend up Γ D := fun _ b => .tail _ (List.mem_map_of_mem b)
  have u : Pf D (VonNeumannArithmetic.ordered (up t) (up z) (up j)) 24 := carry i o
  have h : Pf D R 0 := get List.mem_cons_self
  have b := recover (E.map i) s u h
  have g : Pf D (rename up (label P w A ρ t z)) 460000 := by rw [renLabel]; exact b
  apply openBlock (m:=3) (u:=R) (v:=label P w A ρ t z) k g
  · change price (test P w A ρ j)+64 ≤ K
    have := testDepth P w A ρ j
    unfold price K; omega
  · have := labelDepth s w A ρ t z
    unfold price K; omega

theorem entryRows (E : Order.EqEnv Γ) (s : depth P ≤ 9000)
    (a : Pf Γ (spec P w L A ρ h) 0) (e : Pf Γ (entry h t z) 0) :
    Pf Γ (label P w A ρ t z) 470000 := by
  let B := andF (VonNeumannArithmetic.ordered t.succ z.succ 0) (.mem 0 h.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=B)
  have k : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have o := k.left (of_decide_eq_true rfl)
  have c := carry i a
  rw [renSpec] at c
  have t₀ := (read s c (k.right (of_decide_eq_true rfl))).2
  have b := atOrdered (E.map i) s o (pad t₀ (by decide))
  change Pf Γ (ex B) 0 at e
  apply pad (e.exE (e:=460147) (q:=label P w A ρ t z) ?_ (of_decide_eq_true rfl) ?_) (by decide)
  · rw [renLabel]; exact b
  · have := labelDepth s w A ρ t z
    unfold price K; omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
