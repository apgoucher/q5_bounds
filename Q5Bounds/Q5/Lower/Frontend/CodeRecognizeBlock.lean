import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeSplit

/-! # Opening a block of fields and mapping a block of child witnesses -/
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
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def inside (Γ : List (HF.Formula n)) :
    (k : Nat) → HF.Formula (n+k) → List (HF.Formula (n+k))
  | 0, p => p :: Γ
  | k+1, p => p :: (inside Γ k (ex p)).map (rename Fin.succ)

theorem topField (Γ : List (HF.Formula n)) (k : Nat) (p : HF.Formula (n+k)) :
    D (inside Γ k p) p 0 := by
  cases k <;> rw [inside] <;> exact ax List.mem_cons_self

theorem into (Γ : List (HF.Formula n)) (k : Nat) (p : HF.Formula (n+k)) :
    Force.extend (up k) Γ (inside Γ k p) := by
  induction k with
  | zero =>
    intro x i
    change rename id x ∈ (p :: Γ)
    rw [renameId]
    exact .tail _ i
  | succ k ih =>
    intro x i
    have j := ih (ex p) x i
    rw [inside,show rename (up (k+1)) x = rename Fin.succ (rename (up k) x)
      from (Line.rename_comp ..).symm]
    exact .tail _ (List.mem_map_of_mem j)

theorem carry {f : Fin n → Fin m} {Δ : List (HF.Formula m)}
    (ι : Force.extend f Γ Δ) (a : D Γ p d) : D Δ (rename f p) d := by
  apply (a.subst f).weaken
  intro u i
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp i
  exact ι v hv

theorem safe (b : depth p ≤ 2000) : price p + 64 ≤ cap := by
  unfold price cap
  omega

theorem openFields (k : Nat) {t : HF.Formula (n+k)}
    (f : D Γ (bindSlots k t) d) (low : depth t + 3*k ≤ 2000)
    (hq : depth q ≤ 2000)
    (b : D (inside Γ k t) (rename (up k) q) e) :
    D Γ q (max d e+48*k+3) := by
  induction k generalizing e with
  | zero =>
    change D (t :: Γ) (rename id q) e at b
    rw [renameId] at b
    exact (ap (close (by omega) hq b) f).enlarge le_rfl (by omega)
  | succ k ih =>
    have hq' : depth (rename (up k) q) ≤ 2000 := (depth_rename ..).le.trans hq
    have h : depth (ex t) + 3*k ≤ 2000 := by rw [depth_ex]; omega
    rw [inside,show rename (up (k+1)) q = rename Fin.succ (rename (up k) q)
      from (Line.rename_comp ..).symm] at b
    have z := (topField Γ k (ex t)).exE (q:=rename (up k) q) b
      (safe (by omega)) (safe hq')
    exact (ih f h z).enlarge le_rfl (by omega)

structure Anchor (Γ : List (HF.Formula n)) (s : Fin 6 → Fin n)
    (σ u v : Fin n) (d : Nat) : Prop where
  table : D Γ (entry (s 3) u v) d
  key : D Γ ((VonNeumannArithmetic.number u).imp .bot) d
  assigned : D Γ (.mem σ u) d

variable {σ u v : Fin n}

theorem Anchor.map {f : Fin n → Fin m} {Δ : List (HF.Formula m)}
    (a : Anchor Γ s σ u v d) (ι : Force.extend f Γ Δ) :
    Anchor Δ (f ∘ s) (f σ) (f u) (f v) d :=
  ⟨carry ι a.table,carry ι a.key,carry ι a.assigned⟩

theorem Anchor.grow (a : Anchor Γ s σ u v d) (z : d ≤ e) :
    Anchor Γ s σ u v e :=
  ⟨a.table.enlarge le_rfl z,a.key.enlarge le_rfl z,a.assigned.enlarge le_rfl z⟩

structure Converts (s : Fin 6 → Fin n) (σ u v : Fin n)
    (p q : HF.Formula n) (b d : Nat) : Prop where
  input : depth p ≤ b
  output : depth q ≤ b
  run {Γ : List (HF.Formula n)} {e : Nat} :
    Anchor Γ s σ u v e → D Γ p e → D Γ q (e+d)

theorem Converts.bind {p q : HF.Formula (n+1)} {b : Nat}
    (a : Converts (Fin.succ ∘ s) σ.succ u.succ v.succ p q b d) (small : b ≤ 1900) :
    Converts s σ u v (ex p) (ex q) (b+3) (d+60) := by
  have x := a.input
  have y := a.output
  refine ⟨by rw [depth_ex]; omega,by rw [depth_ex]; omega,?_⟩
  intro Γ e parent h
  have inc : Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
    fun _ i => .tail _ (List.mem_map_of_mem i)
  have body := a.run (parent.map inc) ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
  have c : depth (ex q) ≤ 2000 := by rw [depth_ex]; omega
  exact (h.exE (q:=ex q) (body.exFresh (room c)) (safe (by rw [depth_ex]; omega))
    (safe c)).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
