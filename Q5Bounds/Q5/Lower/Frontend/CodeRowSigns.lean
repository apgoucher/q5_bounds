import Q5Bounds.Q5.Lower.Frontend.CodeSetChild
import Q5Bounds.Q5.Lower.Frontend.CodeRowProp

/-! # Deduction of the signed root under the three signed variables -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Propositional
open MatrixEval.RejectPath
open Children (D cap)
variable {t : Pattern → HF.Formula n}

private theorem tickI (Γ : List (HF.Formula n)) : D Γ tick 2 := by
  have h : Deriv (HF.Formula.bot :: Γ) .bot 0 0 := .hyp List.mem_cons_self
  exact h.impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem room {p : HF.Formula n} (b : depth p ≤ 851) : price p ≤ cap := by
  unfold price cap
  omega

private theorem project {p q : HF.Formula n}
    (u : D Γ (andF p q) d) (b : depth (andF p q) ≤ 851) :
    D Γ p (d+24) ∧ D Γ q (d+24) ∧ depth q ≤ 851 :=
  ⟨u.left (room b),u.right (room b),by rw [depth_and] at b; omega⟩

private theorem pick {f : Bool → HF.Formula n} (v : Bool)
    (u : D Γ (block f) d) (h : depth (block f) ≤ 851) :
    D Γ (f v) (d+24) ∧ depth (f v) ≤ 851 := by
  have r := room h
  rw [block,depth_and] at h
  cases v
  · exact ⟨u.right r,by omega⟩
  · exact ⟨u.left r,by omega⟩

theorem readTable (a b c : Bool) {p : Tree} (low : Small t) (dep : p.height ≤ 4)
    (h : D Γ (table t p) d) : D Γ (checksAt t a b c p) (d+72) := by
  obtain ⟨u,u'⟩ := pick a h (tableDepth low p dep)
  obtain ⟨v,v'⟩ := pick b u u'
  exact (pick c v v').1

theorem signedRoot (a b c : Bool) (low : Small t)
    (x : D Γ (signed a (t .x)) 0) (y : D Γ (signed b (t .y)) 0)
    (z : D Γ (signed c (t .z)) 0) (p : Tree) (dep : p.height ≤ 4)
    (h : D Γ (checksAt t a b c p) d) : D Γ (lit t a b c p) (d+8+64*p.height) := by
  induction p generalizing d with
  | x => exact x.enlarge le_rfl (Nat.zero_le _)
  | y => exact y.enlarge le_rfl (Nat.zero_le _)
  | z => exact z.enlarge le_rfl (Nat.zero_le _)
  | const v =>
    rw [checksAt] at h
    exact (h.mp (tickI Γ)).enlarge (max_le le_rfl le_rfl) (by omega)
  | neg p ih =>
    have bound := traceDepth low a b c (.neg p)
    have small : depth (checksAt t a b c (.neg p)) ≤ 851 := bound.trans (by omega)
    rw [checksAt] at h small
    rw [Tree.height] at dep ⊢
    obtain ⟨u,v,_⟩ := project h small
    exact (u.mp (ih (by omega) v)).enlarge (max_le le_rfl le_rfl) (by omega)
  | bin op p q ih jh =>
    have bound := traceDepth low a b c (.bin op p q)
    have small : depth (checksAt t a b c (.bin op p q)) ≤ 851 := bound.trans (by omega)
    rw [checksAt] at h small
    rw [Tree.height] at dep ⊢
    obtain ⟨u,v,hv⟩ := project h small
    obtain ⟨l,r,_⟩ := project v hv
    exact ((u.mp (ih (by omega) l)).mp (jh (by omega) r)).enlarge
      (max_le (max_le le_rfl le_rfl) le_rfl) (by omega)

private theorem splitAt {p q : HF.Formula n} (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (b : ∀ v : Bool, D (signed v p :: Γ) q d) : D Γ q (d+20) := by
  have yes : D (p :: Γ) q d := b true
  have no : D (p.imp .bot :: Γ) q d := b false
  let Δ := q.imp .bot :: Γ
  have f := yes.weaken (Θ:=p :: Δ) (by
    intro u h
    rcases List.mem_cons.mp h with rfl|i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i))
  have bad : Deriv Δ (q.imp .bot) 0 0 := .hyp List.mem_cons_self
  have np := ((bad.weaken (Θ:=p :: Δ) (fun _ i => .tail _ i)).mp f).impI
  have out := (no.impI.weaken (Θ:=Δ) fun _ i => .tail _ i).mp np
  apply (bad.mp out).impI.classical.enlarge
  · simp only [price,depth,cap]
    omega
  · omega

theorem sound {k : Nat} (hk : k < 20) (low : Small t)
    (h : D Γ (table t (schema k)) d) :
    D Γ (t (Pattern.logical k)) (d+396) := by
  have hr := low (Pattern.logical k)
  obtain ⟨dep,truth⟩ := checked ⟨k,hk⟩
  change (schema k).height ≤ 4 at dep
  apply splitAt (d:=d+376) (low .x) hr
  intro a
  apply splitAt (d:=d+356) (low .y) hr
  intro b
  apply splitAt (d:=d+336) (low .z) hr
  intro c
  let Δ := signed c (t .z) :: signed b (t .y) :: signed a (t .x) :: Γ
  have h' := (readTable a b c low dep h).weaken (Θ:=Δ)
    (fun _ i => .tail _ (.tail _ (.tail _ i)))
  have u := signedRoot a b c low
    ((Deriv.hyp (Δ:=Δ) (.tail _ (.tail _ List.mem_cons_self))).enlarge (Nat.zero_le _) le_rfl)
    ((Deriv.hyp (Δ:=Δ) (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl)
    ((Deriv.hyp (Δ:=Δ) List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl) (schema k) dep h'
  have ht : (schema k).value a b c = true := truth a b c
  rw [lit,ht,schema_code hk] at u
  exact u.enlarge le_rfl (by omega)

end Row.Propositional
end Q5Bounds.Frontend.SetProof
end
