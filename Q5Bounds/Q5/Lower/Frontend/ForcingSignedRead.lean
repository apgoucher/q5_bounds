import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPoint
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedAt

/-! A linked point transports both directions of the relativized formula. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

open GraphKit (Clause)
open Source.Forcing.Realize (tests)

/-- Discharge a conclusion that follows from the two readings in every extension. -/
theorem Scope.proveFrom (run : Calc.PointTransfer) (a : Scope Γ e H U V h)
    (A : HF.Formula r) (pt : Fin r) (small : depth A ≤ 1024) (rr : r ≤ 1024)
    (mass : Calc.mass A ≤ 2^130)
    {σ τ : Fin r → Fin n} (lo : ∀ i, Pf Γ (.mem (σ i) U) h)
    (links : ∀ i, Pf Γ (entry e (σ i) (τ i)) h) (s : depth P ≤ 8192)
    (build : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
        Reading Δ (rename f (rel A U σ)) (.mem (f (σ pt)) R) 2200 (h+2^80) →
        Reading Δ (rename f (rel A V τ)) (.mem (f (τ pt)) R') 2200 (h+2^80) →
        Pf Δ (rename f P) (h+2^90)) :
    Pf Γ P (h+2^190) := by
  let q := P.imp .bot
  have j := Force.addContext Γ q
  have b : Pf (q :: Γ) .bot (max (h+2^90+1) h + 2^180) := by
    refine run (d:=h+2^90+1) (σ:=σ) (τ:=τ) (a.map j) A pt small rr mass
      (fun i => Order.extra q (lo i)) (fun i => Order.extra q (links i)) ?_
    intro m Δ f i R R' t l v
    have proof := build (Force.comp j i) R R' t l v
    have no : Pf Δ ((rename f P).imp .bot) 0 := get (i q List.mem_cons_self)
    exact Force.pad (Force.ap no proof) (by omega)
  apply b.impI.classical.enlarge
  · simp only [price,K,q,depth]; omega
  · omega

private theorem readMember (g : Registry Γ e) (l : Pf Γ (entry e x y) h)
    (u : Pf Γ (entry e R R') h) :
    Reading Γ (.mem x R) (.mem y R') 2200 (h+2^80) := by
  have m : Clause.move (.mem 0 1 : HF.Formula 2) ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have b : Pf Γ (value (.mem x R) (.mem y R')) (max 560 (h+48)+1) :=
    g.applyTwo (P:=.mem 0 1) (List.mem_append_right _ m) (by decide) l u
  exact ⟨Nat.zero_le _,Nat.zero_le _,
    Force.pad (b.left (of_decide_eq_true rfl)) (by omega),
    Force.pad (b.right (of_decide_eq_true rfl)) (by omega)⟩

private theorem throughSets {L R : HF.Formula n}
    (b : Reading Γ P L 2200 d) (u : Reading Γ L R 2200 d) (c : Reading Γ Q R 2200 d) :
    Pf Γ (value P Q) (d+32) := by
  have w := Calc.chain b u (by decide) (by decide)
  have rev : Reading Γ R Q 2200 d := ⟨c.right,c.left,c.write,c.read⟩
  have z := Calc.chain w rev (by decide) (by decide)
  have l := b.left
  have v := c.left
  have cost : price (value P Q) ≤ K := by simp only [price,K,value,depth_and,depth]; omega
  exact Force.pad (z.read.andI z.write cost) (by omega)

theorem Scope.readingFrom (run : Calc.PointTransfer) (a : Scope Γ e H U V h)
    (A : HF.Formula r) (pt : Fin r) (small : depth A ≤ 100) (rr : r ≤ 1024)
    {σ τ : Fin r → Fin n} (lo : ∀ i, Pf Γ (.mem (σ i) U) h)
    (links : ∀ i, Pf Γ (entry e (σ i) (τ i)) h) :
    Reading Γ (rel A U σ) (rel A V τ) 2200 (h+T) := by
  have l := Measure.relDepth A U σ
  have v := Measure.relDepth A V τ
  let P := value (rel A U σ) (rel A V τ)
  have s : depth P ≤ 8192 := by simp only [P,value,depth_and,depth]; omega
  have p : Pf Γ P (h+2^190) := by
    refine a.proveFrom run A pt (small.trans (by decide)) rr (Calc.massOrdinary A small)
      lo links s ?_
    intro m Δ f i R R' t b c
    have u := readMember (x:=f (σ pt)) (y:=f (τ pt)) (a.tags.graph.map i)
      (carry i (links pt)) t
    simp only [P,value,Line.rename_and,rename]
    exact Force.pad (throughSets b u c) (by omega)
  have cost : price P ≤ K := by unfold price K; omega
  exact ⟨by omega,by omega,Force.pad (p.left cost) (by unfold T; omega),
    Force.pad (p.right cost) (by unfold T; omega)⟩

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
