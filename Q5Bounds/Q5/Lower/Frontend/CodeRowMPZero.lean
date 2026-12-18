import Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

/-! # The two zero clauses of the registered arithmetic induction

Distributivity specializes to the empty sum and associativity to a
right-zero product. In both cases a graph fixes all proposed outputs
by the already closed product uniqueness theorem. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic
open DecoderLookup (mpDist mpAssoc)
open private Line.rename_plus Line.rename_prod Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth Unpair.prodDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z u v i j p q w : Fin n}

namespace Ring
open Commutative (Facts)
open AddSeed (Pf Env ap get pad extra)

/-- A single equality result for every product with an empty right factor. -/
theorem input (s : Pf Γ (prodF x i p) 0) : Pf Γ (number x) 512 := by
  have t : Pf Γ (MulAdvance.product x i p) 0 := s
  exact pad (t.left (show price (MulAdvance.product x i p) ≤ AddSeed.K by
    rw [price,MulAdvance.productDepth]; decide)) (by decide)

theorem emptyOutput (A : Facts Γ) (e : Pf Γ (empty i) 24) (s : Pf Γ (prodF x i p) 0) :
    Pf Γ (.eq i p) 18148 := by
  have t := Commutative.productSeed A.data.basis.env (input s) e
  let v := prodF x i i
  have B := A.map (Force.addContext Γ v)
  have h := Unpair.LeftProof.sameMul (x:=x) (y:=i) (u:=i) B.data B.compare
    (get List.mem_cons_self) (extra v (pad s (by decide)))
  exact h.inlineProof t

private theorem shift (E : Env Γ) (a : Pf Γ (.eq x p) 18148)
    (b : Pf Γ (.eq y q) 18148) (c : Pf Γ (.eq z w) 18148) :
    AddAdvance.Agree Γ (three x y z) (three p q w) 18200 := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
  · exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  · exact ⟨pad b (by decide),pad (E.symm b) (by decide)⟩
  · exact ⟨pad c (by decide),pad (E.symm c) (by decide)⟩

theorem distAtZero (A : Facts Γ) (e : Pf Γ (empty i) 24)
    (l : Pf Γ (prodF x i p) 0) (r : Pf Γ (prodF y i q) 0) (t : Pf Γ (prodF u i w) 0) :
    Pf Γ (plus p q w) 20000 := by
  have E := A.data.basis.env
  have z := Commutative.emptyNumber E e
  have b := Unpair.sumZero E (pad z (by decide)) e
  have eq := shift E (emptyOutput A e l) (emptyOutput A e r) (emptyOutput A e t)
  have h := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide)
    _ _ eq (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at h
  exact pad (ap h b) (by decide)

theorem assocAtZero (A : Facts Γ) (e : Pf Γ (empty i) 24)
    (l : Pf Γ (prodF x y u) 0) (r : Pf Γ (prodF y i p) 0) (t : Pf Γ (prodF u i w) 0) :
    Pf Γ (prodF x p w) 20000 := by
  have E := A.data.basis.env
  have b := Commutative.productSeed E (input l) e
  have eq := shift E (pad (E.refl x) (by decide)) (emptyOutput A e r) (emptyOutput A e t)
  have h := AddAdvance.congrFull E (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide)
    _ _ eq (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at h
  exact pad (ap h b) (by decide)

/-- A reusable closure for the two arithmetic clauses, at arbitrary rank. -/
structure Rows (Γ : List (HF.Formula n)) (i : Fin n) (k d : Nat) : Prop where
  dist : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x y u p q w : Fin m}, Deriv Δ (plus x y u) k 0 → Deriv Δ (prodF x (f i) p) k 0 →
    Deriv Δ (prodF y (f i) q) k 0 → Deriv Δ (prodF u (f i) w) k 0 →
    Deriv Δ (plus p q w) k d
  assoc : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {x y u p w : Fin m}, Deriv Δ (rename (fun _ => x) mpDist) k 0 →
    Deriv Δ (prodF x y u) k 0 → Deriv Δ (prodF y (f i) p) k 0 →
    Deriv Δ (prodF u (f i) w) k 0 → Deriv Δ (prodF x p w) k d

private theorem under {P : HF.Formula (n+1)} (t : Build (Γ.map (rename Fin.succ)) P k d) :
    Build Γ (.all P) k (d+4) := by
  intro b
  have r := b
  rw [price,depth] at r
  exact (t (by unfold price; omega)).allI.enlarge (max_le le_rfl b) le_rfl

private theorem assumeAt {P Q : HF.Formula n} (t : Build (P :: Γ) Q k d) :
    Build Γ (.imp P Q) k (d+2) := by
  intro b
  have r := b
  rw [price,depth] at r
  exact (t (by unfold price; omega)).impI.enlarge (max_le le_rfl b) le_rfl

private theorem fresh {r : Fin n → Fin m} (v : Force.extend r Γ Δ) :
    Force.extend (Fin.succ ∘ r) Γ (Δ.map (rename Fin.succ)) := by
  intro p i
  rw [← Line.rename_comp]
  exact List.mem_map_of_mem (v _ i)

private theorem push {r : Fin n → Fin m} (v : Force.extend r Γ Δ) (P : HF.Formula m) :
    Force.extend r Γ (P :: Δ) := fun _ i => .tail _ (v _ i)

private theorem ax {P : HF.Formula n} (h : P ∈ Γ) : Deriv Γ P k 0 :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl

theorem Rows.distLaw (a : Rows Γ i k d) :
    Build Γ (rename (fun _ => i) mpDist) k (d+32) := by
  simp only [mpDist,rename,Line.rename_plus,Line.rename_prod]
  refine under (under (under (under (under (under
    (assumeAt (assumeAt (assumeAt (assumeAt (done ?_))))))))))
  have f := fresh (fresh (fresh (fresh (fresh (fresh (Force.sameContext Γ))))))
  exact a.dist (push (push (push (push f _) _) _) _) (x:=5) (y:=4) (u:=3)
    (ax (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (ax (.tail _ (.tail _ List.mem_cons_self))) (ax (.tail _ List.mem_cons_self))
    (ax List.mem_cons_self)

theorem Rows.assocLaw (a : Rows Γ i k d) :
    Build Γ (rename (fun _ => i) mpAssoc) k (d+28) := by
  simp only [mpAssoc,rename,Line.rename_prod,Line.rename_comp]
  refine under (assumeAt (under (under (under (under
    (assumeAt (assumeAt (assumeAt (done ?_)))))))))
  have f := fresh (Force.sameContext Γ)
  have t := fresh (fresh (fresh (fresh (push f (rename (fun _ => 0) mpDist)))))
  refine a.assoc (push (push (push t _) _) _) (x:=4) (y:=3) (u:=2)
    ?_ (ax (.tail _ (.tail _ List.mem_cons_self))) (ax (.tail _ List.mem_cons_self))
    (ax List.mem_cons_self)
  apply ax
  have h := fresh (fresh (fresh (fresh (Force.sameContext
    (rename (fun _ => (0 : Fin (n+1))) mpDist :: Γ.map (rename Fin.succ))))))
  have j := h _ List.mem_cons_self
  rw [Line.rename_comp] at j
  exact .tail _ (.tail _ (.tail _ j))

theorem Rows.close (a : Rows Γ i k d) (h : 1000 ≤ k) :
    Deriv Γ (ringAt i) k (d+56) := by
  have s : price (ringAt i) ≤ k := by rw [price,ringDepth]; omega
  exact ((a.assocLaw.and a.distLaw) s).enlarge le_rfl (by omega)

theorem start (A : Facts Γ) (e : Pf Γ (empty i) 24) : Rows Γ i AddSeed.K 20000 := by
  constructor
  · intro m Δ f t x y u p q w _ l r z
    exact distAtZero (i:=f i) (A.map t) (Values.carry t e) l r z
  · intro m Δ f t x y u p w _ l r z
    exact assocAtZero (i:=f i) (A.map t) (Values.carry t e) l r z

end Ring

theorem ringZero {U : Fin n} (A : Context Γ U) (h : Strong.Pf Γ (empty i) 24) :
    Strong.Pf Γ (ringAt i) 20080 := by
  have b := A.facts.map (Force.addContext Γ (empty i))
  have m := Ring.start (i:=i) b (AddSeed.get List.mem_cons_self)
  exact ((m.close (by decide)).enlarge (show AddSeed.K ≤ Strong.K from by decide)
    le_rfl).inlineProof h

def Next : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U i j : Fin n},
    Context Γ U → Strong.Pf Γ (successor i j) 24 → Strong.Pf Γ (number i) 512 →
    Strong.Pf Γ (number j) 512 → Strong.Pf Γ (ringAt i) 75 → Strong.Pf Γ (ringAt j) (2^227)

theorem arithmetic (next : Next) : Arithmetic :=
  ⟨fun A h _ => Strong.pad (ringZero A h) (by decide),next⟩

end Q5Bounds.Frontend.SetProof.Row.MP
end
