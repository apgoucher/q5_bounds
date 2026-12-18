import Q5Bounds.Q5.Lower.Frontend.CodeTransposeAgree
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel
import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

/-! # Transport of a value equation across agreement on earlier entries

In each earlier witness the key belongs to i. Retain that guard, the
key, the output, and its membership test, and change only the graph
label of the entry. Both inclusions therefore transport the full
equation. Initiality requires only one inclusion. Neither graph needs
to be admissible in advance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K get pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open GuardRewrite (Bi)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G E i j β : Fin n}

def BelowEntries (Γ : List (HF.Formula n)) (G E i : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a w, Pf Δ (.mem a (f i)) 0 → Pf Δ (entry (f G) a w) 0 →
    Pf Δ (entry (f E) a w) (2^190)

theorem BelowEntries.map (l : BelowEntries Γ G E i) (u : Force.extend f Γ Δ) :
    BelowEntries Δ (f G) (f E) (f i) := fun j => l (comp u j)

private theorem underGuard (l : BelowEntries Γ G E i) (a w : Fin n)
    (g : Pf Γ (.mem a i) 0) : Pf Γ ((entry G a w).imp (entry E a w)) (2^190+2) := by
  have u := Force.addContext Γ (entry G a w)
  exact (l u a w (Order.extra _ g) (get List.mem_cons_self)).impI.enlarge
    (of_decide_eq_true rfl) le_rfl

theorem earlierOfEntries (l : BelowEntries Γ G E i) (r : BelowEntries Γ E G i)
    (x : Fin n) : Bi Γ (Table.earlier G i x) (Table.earlier E i x) K (2^190+81) := by
  let A := HF.Formula.mem (1 : Fin (n+2)) i.succ.succ
  let Ξ := A :: GuardRewrite.lift (GuardRewrite.lift Γ)
  have u : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ z => List.mem_map_of_mem z
  have j : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ :=
    comp u (Order.added A (GuardRewrite.lift Γ))
  have m : Pf Ξ A 0 := get List.mem_cons_self
  have a := Bi.ofProofs (underGuard (l.map j) 1 0 m) (underGuard (r.map j) 1 0 m)
  have b := a.and (Bi.refl (orF (.mem x.succ.succ 0) (.eq x.succ.succ 0)))
  exact Bi.ex (Bi.ex (Bi.guardAnd b))

private theorem valueSize (G β i j : Fin n) : depth (Table.value G β i j) ≤ 80 := by
  simp only [Table.value,Order.Compose.iffF,GraphKit.depth_and,Switch.orDepth,depth,
    Table.earlier,GraphKit.depth_ex,Table.depEntry]; decide

theorem valueOfEntries (l : BelowEntries Γ G E i) (r : BelowEntries Γ E G i)
    (v : Pf Γ (Table.value G β i j) (2^190)) :
    Pf Γ (Table.value E β i j) (2^191) := by
  have u : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ z => List.mem_map_of_mem z
  have a := earlierOfEntries (l.map u) (r.map u) 0
  have b := (Bi.refl (.mem 0 β.succ)).or a
  have c : Bi Γ (Table.value G β i j) (Table.value E β i j) K (2^190+129) :=
    Bi.all ((Bi.refl (.mem 0 j.succ)).iff b)
  have a := valueSize G β i j
  have b := valueSize E β i j
  exact pad (c.use v (by simp only [price,K,depth]; omega)) (by decide)

theorem initialOfEntries (l : BelowEntries Γ G E i)
    (v : Pf Γ (Table.initial G i) (2^190)) :
    Pf Γ (Table.initial E i) (2^191) := by
  let A := HF.Formula.mem 0 i.succ
  let B := entry G.succ.succ 1 0
  have f := Order.added A Γ
  have g := Order.added B (A :: GuardRewrite.lift Γ)
  have j := comp f g
  have q := (Hit.mk v (of_decide_eq_true rfl)).fresh.start
  have m : Pf (A :: GuardRewrite.lift Γ) A 0 := get List.mem_cons_self
  have e := l j 1 0 (carry g m) (get List.mem_cons_self)
  have step : Goal (A :: GuardRewrite.lift Γ) (ex (entry E.succ.succ 1 0)) (2^190+60) := by
    refine q.elim (e:=2^190+12) ?_
    have h : Goal (B :: GuardRewrite.lift (A :: GuardRewrite.lift Γ))
        (ex (entry E.succ.succ.succ 2 0)) (2^190+12) := by
      apply Goal.witness 0
      exact done e
    exact h
  exact pad (step.imp.all (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
