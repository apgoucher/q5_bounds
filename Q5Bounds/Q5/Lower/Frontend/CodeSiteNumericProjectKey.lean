import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectTail

/-! # Distinguishing the seventeen guard patterns

Use three numbers. The kind is part of the address. The next is the
first projection of the program. Only three combinations need a third
test, for variables, applications and existential roots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open private Line.rename_plus Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k t d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {c a b h r w x y z u v l i j : Fin n}
  {p q : Policy} {ρ : Fin (1+p.width) → Fin n} {σ : Fin (1+q.width) → Fin n}
open private Initial.project from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailRead

def primary : Policy → Nat
  | .head | .tail => 0
  | .zero | .next | .add | .mul => 2
  | .constant v => truthTag v
  | .neg => 4 | .gate g => g.tag | .eq => 3 | .lt | .some => 10 | .all => 9

def secondary : Policy → Nat
  | .tail => 1
  | .next => 1 | .add => 2 | .mul => 3
  | .lt => 3 | .some => 5
  | _ => 0

private def read : Nat → Nat → Nat → Policy
  | 0, 0, 0 => .head | 0, 0, _ => .tail
  | 0, 2, 0 => .zero | 0, 2, 1 => .next | 0, 2, 2 => .add | 0, 2, _ => .mul
  | 1, 0, _ => .constant false | 1, 1, _ => .constant true
  | 1, 4, _ => .neg | 1, 3, _ => .eq
  | 1, 5, _ => .gate .both | 1, 6, _ => .gate .either
  | 1, 7, _ => .gate .arrow | 1, 8, _ => .gate .iff
  | 1, 10, 3 => .lt | 1, 10, _ => .some
  | _, _, _ => .all

private theorem read_stamp (p : Policy) : read p.kind p.primary p.secondary = p := by
  cases p with
  | constant v => cases v <;> rfl
  | gate g => cases g <;> rfl
  | _ => rfl

private inductive Mode where
  | flat | variableIndex | app | quant

private def mode : Nat → Nat → Mode
  | 0, 0 => .variableIndex
  | 0, 2 => .app
  | 1, 10 => .quant
  | _, _ => .flat

private def Tag (Γ : List (HF.Formula n)) (x : Fin n) (k : Nat) :=
  ∃ h v, Pf Γ (numeralF h k) 0 ∧ Pf Γ (pairF h v x) 6200

private def Inner (Γ : List (HF.Formula n)) (x : Fin n) (s : Nat) : Mode → Prop
  | .flat => s = 0
  | .variableIndex => (s = 0 ∧ Pf Γ (numeralF x 0) 0) ∨
      (s = 1 ∧ ∃ i o, Pf Γ (numeralF o 1) 0 ∧ Pf Γ (plus i o x) 0)
  | .app => Tag Γ x s
  | .quant => ∃ b v, Pf Γ (pairF b v x) 0 ∧ Tag Γ v s

private def Stamp (Γ : List (HF.Formula n)) (p : Policy) (x : Fin n) :=
  ∃ h u, Pf Γ (numeralF h p.primary) 0 ∧ Pf Γ (pairF h u x) 0 ∧
    Inner Γ u p.secondary (mode p.kind p.primary)

private theorem small (p : Policy) : p.primary ≤ 31 ∧ p.secondary ≤ 31 := by
  cases p with
  | constant v => cases v <;> decide
  | gate g => cases g <;> decide
  | _ => decide

private theorem tagConflict (A : Base Γ) (eq : Pf Γ (.eq c x) d)
    (a : Tag Γ c k) (b : Tag Γ x t) (hk : k ≤ 31) (ht : t ≤ 31) (ne : k ≠ t) :
    Pf Γ .bot (d+2^226) := by
  obtain ⟨h,r,lit,node⟩ := a
  obtain ⟨u,v,label,built⟩ := b
  have y := Initial.project A eq node built h u (.inl ⟨rfl,rfl⟩)
  exact pad (distinct A ht hk ne (pad label (by decide)) (pad lit (by decide)) y) (by omega)

private theorem conflict (A : Base Γ) (eq : Pf Γ (.eq c x) d) (m : Mode)
    (a : Inner Γ c k m) (b : Inner Γ x t m) (hk : k ≤ 31) (ht : t ≤ 31) (ne : k ≠ t) :
    Pf Γ .bot (d+2^228) := by
  cases m with
  | flat => exact False.elim (ne (Eq.trans a (Eq.symm b)))
  | app => exact pad (tagConflict A eq a b hk ht ne) (by omega)
  | quant =>
    obtain ⟨z,r,h,a'⟩ := a
    obtain ⟨w,v,g,b'⟩ := b
    exact pad (tagConflict A (projectPair A eq h g).2 a' b' hk ht ne) (by omega)
  | variableIndex =>
    rcases a with ⟨rfl,h⟩|⟨rfl,i,o,h,f⟩ <;> rcases b with ⟨rfl,l⟩|⟨rfl,j,v,l,g⟩
    · exact False.elim (ne rfl)
    · exact pad (tailNe A l g h (Order.AtRank.symm (by decide) A.eq eq)) (by omega)
    · exact pad (tailNe A h f l eq) (by omega)
    exact False.elim (ne rfl)

private theorem incompatible (A : Base Γ) (eq : Pf Γ (.eq c x) d)
    (ps : Stamp Γ p c) (qs : Stamp Γ q x) (same : p.kind = q.kind) (ne : p ≠ q) :
    Pf Γ .bot (d+2^229) := by
  obtain ⟨h,r,t,u,v⟩ := ps
  obtain ⟨l,y,s,g,w⟩ := qs
  have a := projectPair A eq u g
  by_cases hp : p.primary = q.primary
  · have diff : p.secondary ≠ q.secondary := by
      intro i
      apply ne
      exact (read_stamp p).symm.trans (by rw [same,hp,i,read_stamp])
    rw [same,hp] at v
    exact pad (conflict A a.2 _ v w (small p).2 (small q).2 diff) (by omega)
  exact pad (distinct A (small q).1 (small p).1 hp (pad s (by decide)) (pad t (by decide)) a.1)
    (by omega)

private theorem stamp (A : Base Γ) (s : Input p Γ ρ) : Stamp Γ p (ρ p.code) := by
  cases p with
  | head =>
    exact ⟨ρ 2,ρ 2,s.lit 0 2 0 rfl,s.node 1 2 2 1 rfl,.inl ⟨rfl,s.lit 0 2 0 rfl⟩⟩
  | tail =>
    exact ⟨ρ 9,ρ 6,s.lit 0 9 0 rfl,s.node 3 9 6 5 rfl,
      .inr ⟨rfl,ρ 7,ρ 8,s.lit 1 8 1 rfl,s.sum⟩⟩
  | zero =>
    have l := s.lit 0 4 0 rfl
    exact ⟨ρ 3,ρ 4,s.lit 1 3 2 rfl,s.node 2 3 4 2 rfl,ρ 4,ρ 4,l,zeroNode A l⟩
  | next =>
    exact ⟨ρ 6,ρ 3,s.lit 2 6 2 rfl,s.node 5 6 3 2 rfl,ρ 7,ρ 4,s.lit 1 7 1 rfl,
      pad (s.node 4 7 4 3 rfl) (by decide)⟩
  | constant v =>
    exact ⟨ρ 3,ρ 5,s.lit 2 3 (truthTag v) rfl (by simp [count]),
      s.node 3 3 5 2 rfl (by simp [count]),by cases v <;> rfl⟩
  | neg => exact ⟨ρ 5,ρ 4,s.lit 1 5 4 rfl,s.node 2 5 4 3 rfl,rfl⟩
  | gate g =>
    exact ⟨ρ 7,ρ 4,s.lit 1 7 g.tag rfl (by simp [count]),
      s.node 3 7 4 3 rfl (by simp [count]),by cases g <;> rfl⟩
  | add =>
    exact ⟨ρ 4,ρ 1,s.lit 1 4 2 rfl,s.node 5 4 1 0 rfl,ρ 4,ρ 2,s.lit 1 4 2 rfl,
      pad (s.node 4 4 2 1 rfl) (by decide)⟩
  | mul =>
    exact ⟨ρ 5,ρ 1,s.lit 1 5 2 rfl,s.node 6 5 1 0 rfl,ρ 4,ρ 2,s.lit 2 4 3 rfl,
      pad (s.node 5 4 2 1 rfl) (by decide)⟩
  | eq => exact ⟨ρ 3,ρ 1,s.lit 2 3 3 rfl,s.node 5 3 1 0 rfl,rfl⟩
  | lt =>
    exact ⟨ρ 14,ρ 2,s.lit 4 14 10 rfl,s.node 17 14 2 1 rfl,ρ 18,ρ 3,s.node 16 18 3 2 rfl,
      ρ 15,ρ 4,s.lit 3 15 3 rfl,pad (s.node 15 15 4 3 rfl) (by decide)⟩
  | some =>
    exact ⟨ρ 18,ρ 1,s.lit 5 18 10 rfl,s.node 23 18 1 0 rfl,ρ 23,ρ 2,s.node 22 23 2 1 rfl,
      ρ 19,ρ 3,s.lit 4 19 5 rfl,pad (s.node 21 19 3 2 rfl) (by decide)⟩
  | all => exact ⟨ρ 19,ρ 1,s.lit 5 19 9 rfl,s.node 24 19 1 0 rfl,rfl⟩

theorem exclude (A : Base Γ) (a : Input p Γ ρ) (b : Input q Γ σ) (same : p.kind = q.kind)
    (ne : p ≠ q) (eq : Pf Γ (.eq (ρ p.code) (σ q.code)) d) : Pf Γ .bot (d+2^229) :=
  incompatible A eq (stamp A a) (stamp A b) same ne

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
