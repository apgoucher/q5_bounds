import Q5Bounds.Q5.Lower.Frontend.CodeJointClose
import Q5Bounds.Q5.Lower.Frontend.CodeJointLocal
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite

/-! # A single selected name at every condition

The first two binders are ordinary set quantifiers. The name is chosen
before the condition, with no dependence on the later forced argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {h q : Fin n} {τ : Fin 5 → Fin n} {f : Fin n → Fin m} {P : HF.Formula 5}
attribute [local irreducible] Force.tr

/-- The condition is slot zero. The forcing matrix sees x, h, the source
and the four parameters, in that order. -/
def frozen (w : Site n) (h : Fin n) (τ : Fin 5 → Fin n) (P : HF.Formula 5) :=
  andF (named w h) (.all ((Force.valid (w.map Fin.succ) 0).imp
    (tr (w.map Fin.succ) 0 (Fin.succ ∘ Fin.cases h τ) (.all (iffAt P)))))

def selection (w : Site n) (τ : Fin 5 → Fin n) (P : HF.Formula 5) :=
  ex (frozen (w.map Fin.succ) 0 (Fin.succ ∘ τ) P)

theorem frozenMap (f : Fin n → Fin m) :
    rename f (frozen w h τ P) = frozen (w.map f) (f h) (f ∘ τ) P := by
  have e : f ∘ Fin.cases h τ = Fin.cases (f h) (f ∘ τ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [frozen,Line.rename_and,rename,rename,tr,Line.Ground.renameTranslate]
  rw [show (Fin.cases 0 (Fin.succ ∘ f)) ∘ (Fin.succ ∘ Fin.cases h τ) =
    Fin.succ ∘ (f ∘ Fin.cases h τ) from rfl,e]
  rw [frozen,tr]
  rfl

theorem selectionMap (f : Fin n → Fin m) :
    rename f (selection w τ P) = selection (w.map f) (f ∘ τ) P := by
  rw [selection,Line.rename_ex,frozenMap]
  rfl

theorem frozenDepth (s : depth P ≤ 9000) : depth (frozen w h τ P) ≤ 36180 := by
  have b := smallIff s
  have u : depth (tr (w.map Fin.succ) 0 (Fin.succ ∘ Fin.cases h τ) (.all (iffAt P))) ≤
      86 + 4 * depth (.all (iffAt P)) := by rw [tr]; exact Line.Ground.depth_bound ..
  simp only [frozen,depth_and,depth,named,Force.valid] at u ⊢
  omega

theorem selectionDepth (s : depth P ≤ 9000) : depth (selection w τ P) ≤ 36200 := by
  rw [selection,depth_ex]
  have u := frozenDepth (w:=w.map Fin.succ) (h:=0) (τ:=Fin.succ ∘ τ) s
  omega

private theorem makeFrozen (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (l : ∀ i, Pf Γ (named w (τ i)) 512)
    (a : Filtered Γ w (τ 0) h (tail τ) P) (live : Pf Γ (named w h) 512) :
    Pf Γ (frozen w h τ P) (47*T+36) := by
  have r := frozenDepth (w:=w) (h:=h) (τ:=τ) s
  have r' : price (frozen w h τ P) ≤ K := by unfold price K; omega
  unfold frozen
  apply (live.andI (e:=47*T+12) ?_ r').enlarge le_rfl (by decide)
  let U := Force.valid (w.map Fin.succ) 0
  let Λ := U :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Λ := fun _ hu => .tail _ (List.mem_map_of_mem hu)
  have v : Pf Λ (Force.valid (w.map Fin.succ) 0) 512 := get List.mem_cons_self
  have z : Pf Λ (tr (w.map Fin.succ) 0 (Fin.succ ∘ Fin.cases h τ) (.all (iffAt P))) (47*T+6) := by
    have b := smallIff s
    apply forallI (by simp only [depth,B]; omega)
    intro m Δ g j x lx
    have k := comp i j
    refine exactAt _ (A.map k) (C.map k) s (carryValid j v) (a.map k) ?_
    exact Fin.cases lx (Fin.cases (Foundation.carryName j (Foundation.carryName i live))
      (fun t => Foundation.carryName j (Foundation.carryName i (l t))))
  apply z.impI.allI.enlarge _ le_rfl
  simp only [price,frozen,depth_and,depth,U,Force.valid,K] at r ⊢
  omega

private theorem exhibit (s : depth P ≤ 9000) (a : Pf Γ (frozen w h τ P) d) :
    Pf Γ (selection w τ P) (d+12) := by
  have u := selectionDepth (w:=w) (τ:=τ) s
  apply Deriv.exI h _ (show price (selection w τ P) ≤ K by unfold price K; omega)
  rw [frozenMap]
  exact a

/-- Ground Separation with one witness that works for every condition.
The five original names are already fixed in the extended context. -/
theorem Offers.freeze (o : Offers Γ w P) (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (s : depth P ≤ 9000) (i : Force.extend f Γ Δ) (τ : Fin 5 → Fin m)
    (l : ∀ j, Pf Δ (named (w.map f) (τ j)) 512) :
    Pf Δ (selection (w.map f) τ P) (55*T+10) := by
  let E := selection (w.map f) τ P
  have u : depth E ≤ 36200 := selectionDepth s
  have j := addContext Δ (N E)
  have bad : Pf (N E :: Δ) .bot (55*T) := by
    apply o (comp i j) τ (fun t => Foundation.carryName j (l t))
    intro k Θ g b h live a
    have hno : Pf Θ ((rename g E).imp .bot) 0 :=
      carry b (get List.mem_cons_self : Pf (N E :: Δ) (N E) 0)
    unfold E at hno
    rw [selectionMap] at hno
    let z := named ((w.map f).map g) h
    have c := addContext Θ z
    have e := comp (comp i j) (comp b c)
    have found := makeFrozen (τ:=g ∘ τ) (A.map e) (C.map e) s
      (fun t => Foundation.carryName (comp j (comp b c)) (l t))
      (a.map c) (get List.mem_cons_self)
    have clash := (Order.extra z hno).mp (exhibit s found)
    apply (live.cut clash).enlarge _ (by decide)
    simp only [price,depth,named,K]
    omega
  apply bad.impI.classical.enlarge _ le_rfl
  change max (max K (price (N (N E)))) (price E) ≤ K
  simp only [price,depth,K]
  omega

/-- Reopen the same witness at any valid condition in any extension. -/
theorem frozenAtLarge (s : depth P ≤ 9000) (a : Pf Γ (frozen w h τ P) 0)
    (i : Force.extend f Γ Δ) {q : Fin m} (v : Pf Δ (Force.valid (w.map f) q) d) :
    Pf Δ (tr (w.map f) q (Fin.cases (f h) (f ∘ τ)) (.all (iffAt P))) (max 24 d+3) := by
  have b := carry i a
  rw [frozenMap] at b
  have u := frozenDepth (w:=w.map f) (h:=f h) (τ:=f ∘ τ) s
  have r : price (frozen (w.map f) (f h) (f ∘ τ) P) ≤ K := by unfold price K; omega
  have y := (b.right r).allE q
  rw [rename,tr,Line.Ground.renameTranslate] at y
  rw [tr]
  apply (y.mp v).enlarge
  · simp only [frozen,tr,price,depth_and,depth,K] at u ⊢
    omega
  · omega

/-- The numerical checks use the smaller predicate depth bound. -/
theorem frozenAt (s : depth P ≤ 900) (a : Pf Γ (frozen w h τ P) 0)
    (i : Force.extend f Γ Δ) {q : Fin m} (v : Pf Δ (Force.valid (w.map f) q) d) :
    Pf Δ (tr (w.map f) q (Fin.cases (f h) (f ∘ τ)) (.all (iffAt P))) (max 24 d+3) :=
  frozenAtLarge (s.trans (by decide)) a i v

/-- Open a ground slot for the selected set. Its name and law can be reused
in the continuation, whose result mentions only the old slots. -/
theorem Offers.withFrozen (o : Offers Γ w P) (A : Foundation.Data Γ w)
    (C : NameClosure Γ w) (s : depth P ≤ 9000) (i : Force.extend f Γ Δ)
    (τ : Fin 5 → Fin m) (l : ∀ j, Pf Δ (named (w.map f) (τ j)) 512)
    {u : HF.Formula m} (room : price u + 64 ≤ K)
    (next : ∀ {k : Nat} {Θ : List (HF.Formula k)} {g : Fin m → Fin k},
      Force.extend g Δ Θ → ∀ h, Pf Θ (named ((w.map f).map g) h) 512 →
      Pf Θ (frozen ((w.map f).map g) h (g ∘ τ) P) 0 →
      Pf Θ (rename g u) d) :
    Pf Δ u (max (55*T+10) d+48) := by
  have z := selectionDepth (w:=w.map f) (τ:=τ) s
  have rank : price (selection (w.map f) τ P) + 64 ≤ K := by unfold price K; omega
  apply (o.freeze A C s i τ l).exE _ rank room
  let a := frozen ((w.map f).map Fin.succ) 0 (Fin.succ ∘ τ) P
  let Λ := a :: Δ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Δ Λ := fun _ hx => .tail _ (List.mem_map_of_mem hx)
  have h : Pf Λ a 0 := get List.mem_cons_self
  have r : price a ≤ K := by
    change price (ex a) + 64 ≤ K at rank
    simp only [price,depth_ex] at rank ⊢
    omega
  exact next j 0 (pad (h.left r) (by decide)) h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select

namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Prepared.point from Q5Bounds.Q5.Lower.Frontend.CodePrepared
variable {m d : Nat} {Δ : List (HF.Formula m)} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin m}

def Select.headMap : Fin 12 → Fin 19 := Prepared.Bearing.shift ∘ Prepared.point

theorem Select.headExtension (Λ : List (HF.Formula 1)) :
    Force.extend Select.headMap (SetProof.atSite Λ) (Prepared.Bearing.HeadSite.expanded Λ) := by
  exact Force.comp (Select.localExtension Λ _) (Prepared.Bearing.HeadSite.localExtension Λ)

/-- The five names may have been chosen after opening the pinned graph.
The same site is retained through the fresh witness slot. -/
theorem Orders.withFrozenAtHead (r : Orders Ω) (s : depth P ≤ 210)
    (law : closedAtInput (Filter.law P) ∈ Ω)
    (i : Force.extend α (Prepared.Bearing.HeadSite.expanded (theory (full Ω))) Δ)
    (τ : Fin 5 → Fin m) (l : ∀ j, Pf Δ (named ⟨α 14,α 15,α 16⟩ (τ j)) 512)
    {u : HF.Formula m} (room : price u + 64 ≤ K)
    (next : ∀ {k : Nat} {Θ : List (HF.Formula k)} {g : Fin m → Fin k},
      Force.extend g Δ Θ → ∀ h, Pf Θ (named ⟨g (α 14),g (α 15),g (α 16)⟩ h) 512 →
      Pf Θ (Select.frozen ⟨g (α 14),g (α 15),g (α 16)⟩ h (g ∘ τ) P) 0 →
      Pf Θ (rename g u) d) :
    Pf Δ u (max (55*T+10) d+48) :=
  Select.Offers.withFrozen (Γ:=site (full Ω)) (w:=progressSite) (P:=P)
    (r.extraOffers (s.trans (by decide)) law) (checks (full Ω)).data (setupNumbers (checks (full Ω))).closed
    (s.trans (by decide)) (Force.comp (Select.headExtension (theory (full Ω))) i) τ l room next

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
