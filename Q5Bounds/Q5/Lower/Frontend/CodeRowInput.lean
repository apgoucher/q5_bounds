import Q5Bounds.Q5.Lower.Frontend.CodeRowInputBook
import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # Unpacking a numerical proof line inside the decoder book

The two unpairings expose the header, tag and payload. Their graph
proofs supply the entire compiled equality. The last four witnesses
come from the book's own omega domain.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open DecoderArithmetic (Trace Build done Closed components unpair)
open Recognize (fields packet shape layout parts fieldsDepth whereAt)
open Prepared (telescope shiftSlots)

abbrev B := DecoderArithmetic.budget

private theorem shapeProof {i h k v b : Fin n} (refl : ∀ u, D Γ (.eq u u) d)
    (a : D Γ (pairF h b i) d) (c : D Γ (pairF k v b) d) :
    Build Γ (shape i h k v) cap (d+180) := by
  let ρ := layout i h k v
  have l : Trace Γ ρ cap d (.var 3) i := .var 3 (refl i)
  have r : Trace Γ ρ cap d (.pair (.var 2) (.pair (.var 1) (.var 0))) i :=
    .pair (.var 2 (refl h)) (.pair (.var 1 (refl k)) (.var 0 (refl v)) c) a
  exact l.equal r

private theorem limits (u : HF.Formula 17) (a : depth u ≤ 950) :
    price u ≤ cap ∧ price (telescope 10 7 u)+64 ≤ cap := by
  rw [price,price,Prepared.telescopeDepth]
  unfold cap
  omega

private theorem packetBlock : packet = telescope 10 7 fields := rfl

theorem pack {h k v j a b c t : Fin n} (ρ : Fin 10 → Fin n)
    (refl : ∀ u, D Γ (.eq u u) d)
    (nh : D Γ (number h) d) (nk : D Γ (number k) d) (nv : D Γ (number v) d)
    (l : D Γ (pairF h j (ρ 4)) d) (r : D Γ (pairF k v j) d)
    (base : D Γ (numeralF a 28) d) (step : D Γ (successor a b) d)
    (more : D Γ (triple (successor b c) (successor c t) (number t)) d) :
    D Γ (rename ρ packet) (d+360) := by
  let σ : Fin 17 → Fin n := Fin.cases t (Fin.cases c (Fin.cases b (Fin.cases a
    (Fin.cases v (Fin.cases k (Fin.cases h ρ))))))
  have proof : D Γ (rename σ fields) (d+276) := by
    have low : price (rename σ fields) ≤ cap := by
      rw [price,depth_rename]
      exact (limits fields fieldsDepth).1
    have p := (done nh).and ((done nk).and (done nv))
    have q := (shapeProof refl l r).and ((done base).and (done step))
    have m := p.and (q.and (done more))
    simp only [fields,triple,Line.rename_and,Line.rename_number,shape,
      Children.renameFormula,Line.rename_num] at low ⊢
    have z : σ ∘ layout 11 6 5 4 = layout (ρ 4) h k v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            have a : i = 0 := Subsingleton.elim ..
            subst i
            rfl
    rw [z] at low ⊢
    exact (m low).enlarge le_rfl (by omega)
  have z := Prepared.closeBlock (r:=10) (m:=7) (u:=fields) (f:=σ) proof
    ((Nat.le_add_right _ _).trans (limits fields fieldsDepth).2)
  have eq : σ ∘ shiftSlots 10 7 = ρ := funext fun i => rfl
  rw [eq,← packetBlock,Nat.add_assoc] at z
  exact z

theorem room (ρ : Fin 10 → Fin n) :
    price (rename ρ packet)+64 ≤ cap := by
  rw [price,depth_rename,packetBlock]
  exact (limits fields fieldsDepth).2

structure PairRow (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop where
  left : D Γ (number x) B
  right : D Γ (number y) B
  pair : D Γ (pairF x y z) B

variable {Δ : List (HF.Formula m)} {f : Fin n → Fin m}

theorem PairRow.map (a : PairRow Γ x y z) (i : Force.extend f Γ Δ) :
    PairRow Δ (f x) (f y) (f z) := by
  have t := carry i a.pair
  rw [Line.rename_pair] at t
  exact ⟨carry i a.left,carry i a.right,t⟩

open private DecoderArithmetic.eliminate DecoderArithmetic.componentSize
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

theorem split (ρ : Fin 10 → Fin n) (a : Closed Γ unpair) (h : D Γ (number z) B)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {x y : Fin m},
      PairRow Δ x y (f z) → D Δ (rename (f ∘ ρ) packet) (B+d)) :
    D Γ (rename ρ packet) (B+(d+99)) := by
  have l := DecoderArithmetic.eliminate (u:=ex (ex (components 1 0 2))) a
    (by decide +kernel) h
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at l
  let g := shiftSlots n 2
  let u := components (1 : Fin (n+2)) 0 (g z)
  let Θ := u :: Γ.map (rename g)
  have i : Force.extend g Γ Θ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have b : D Θ u 0 := ax List.mem_cons_self
  have s := DecoderArithmetic.componentSize (1 : Fin (n+2)) 0 (g z)
  have t : price u ≤ cap := by unfold price cap u; omega
  have v : price (andF (number 0) (pairF 1 0 (g z))) ≤ cap := by
    rw [components,depth_and] at s
    unfold price cap
    omega
  have row : PairRow Θ 1 0 (g z) := ⟨(b.left t).enlarge le_rfl (by decide),
    ((b.right t).left v).enlarge le_rfl (by decide),
    ((b.right t).right v).enlarge le_rfl (by decide)⟩
  have c : D Θ (rename g (rename ρ packet)) (B+d) := by
    rw [Line.rename_comp]
    exact use i row
  have q : D Γ (telescope n 2 u) (B+3) := l
  apply (Prepared.openBlock q c _ (room ρ)).enlarge le_rfl
  · omega
  · rw [price,Prepared.telescopeDepth]
    unfold cap u
    omega

private theorem closedMap {q : HF.Formula 0} (i : Force.extend f Γ Δ)
    (v : Order.closed n q ∈ Γ) : Order.closed m q ∈ Δ := by
  have h := i _ v
  rw [Order.closed,Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0
    from funext fun j => j.elim0] at h
  exact h

theorem openedAt (Ξ : List (HF.Formula 5)) :
    Force.extend (Children.up 5) Ξ (opened Ξ) := by
  intro q h
  have z : rename (Children.up 3) q ∈ other Ξ :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))))
  have t := Children.intoOpened (other Ξ) (Children.body Children.slots 2 1 0) _ z
  rw [Line.rename_comp] at t
  exact t

theorem liftEquality (i : Force.extend f Γ Δ) (e : Order.EqEnv Γ) : Order.EqEnv Δ :=
  ⟨closedMap i e.r,closedMap i e.s,closedMap i e.t,closedMap i e.m⟩

private theorem same (e : Order.EqEnv Γ) (t : D Γ (.eq x y) 0) (z : Fin n) :
    D Γ (Recognize.sameMembers x y z) 39 := by
  have v := Order.AtRank.refl (k:=cap) (by decide) e z
  have a := Order.AtRank.mem (by decide) e v t
  have b := Order.AtRank.mem (by decide) e v (Order.AtRank.symm (by decide) e t)
  exact a.andI b (of_decide_eq_true rfl)

theorem membership (e : Order.EqEnv Γ) : D Γ (Recognize.membershipLaw n) 53 := by
  let p := HF.Formula.eq (1 : Fin (n+2)) 0
  let Δ := p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have h : D Δ p 0 := ax List.mem_cons_self
  have b := same (x:=2) (y:=1) (e.fresh.fresh.push p).fresh (h.subst Fin.succ) 0
  exact b.allI.impI.allI.allI.enlarge (of_decide_eq_true rfl) le_rfl

end Q5Bounds.Frontend.SetProof.Row.Input
end
