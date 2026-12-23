import Q5Bounds.Q5.Lower.Frontend.CodeSetUniversal

/-! # Reading the ordinary theory leaf from a decoder book

The book is projected in the original five slots. Only the final
two-slot field needs to be specialized, at the three row parameters.
-/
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
open private Line.encoded from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.book_depth Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

namespace Children

def theoryTag (i : Fin n) : HF.Formula n :=
  rename (fun _ => i) (Line.theoryNode.compile (fun _ => (0 : Fin 1)))

private structure Part (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n)
    (p : HF.Formula m) (d : Nat) : Prop where
  proof : D Γ (rename ρ p) d
  small : depth p ≤ 950

private theorem Part.tail {ρ : Fin m → Fin n} {p q : HF.Formula m}
    (h : Part Γ ρ (andF p q) d) : Part Γ ρ q (d+24) := by
  obtain ⟨a,b⟩ := h
  rw [Line.rename_and] at a
  rw [depth_and] at b
  refine ⟨a.right ?_,by omega⟩
  simp only [price,depth_and,depth_rename,cap]
  omega

private theorem Part.atSlot {ρ : Fin m → Fin n} {p : HF.Formula (m+1)}
    (h : Part Γ ρ (.all p) d) (i : Fin n) :
    Part Γ (Fin.cases i ρ) p (d+2) := by
  obtain ⟨a,b⟩ := h
  refine ⟨a.specialise i ?_,?_⟩
  · unfold price cap
    omega
  · rw [depth] at b
    omega

theorem Frame.theoryField (f : Frame Γ s) :
    D Γ (rename (two (s 2) (s 3)) Line.theoryF) 144 := by
  have t : Part Γ (Atomic.five (s 1) (s 2) (s 3) (s 4) (s 5)) Line.bookF 0 :=
    ⟨f.valid,Line.book_depth⟩
  unfold Line.bookF at t
  have last := t.tail.tail.tail.tail.tail.tail.proof
  rw [Line.rename_comp,SetArithmetic.two_map] at last
  exact last

theorem Frame.theoryAt (f : Frame Γ s) (i a σ : Fin n) :
    D Γ ((active s i a σ).imp ((theoryTag i).imp (answer s a σ))) 150 := by
  have h : Part Γ (two (s 2) (s 3)) Line.theoryF 144 :=
    ⟨f.theoryField,Line.theory_depth.trans (by decide)⟩
  unfold Line.theoryF at h
  have t := (((h.atSlot i).atSlot a).atSlot σ).proof
  rw [rename,rename,Line.encoded,Line.rename_comp,Line.rename_comp,Line.rename_comp,
    Decoder.four_map,Decoder.four_map] at t
  exact t

end Children

namespace Row
open Children (D slots)

def tag : HF.Formula 8 := Children.theoryTag 2

def other (Ξ : List (HF.Formula 5)) : List (HF.Formula 8) :=
  tag.imp .bot :: context Ξ

theorem activeEq : active = Children.active slots 2 1 0 := by
  rw [active,Line.rename_comp,Decoder.four_map]
  rfl

theorem responseEq : response = Children.answer slots 1 0 := by
  rw [response,Line.Ground.response,Line.rename_comp,Decoder.four_map]
  rfl

/-- The active-line hypothesis discharges the first premise of the
specialized law. The remaining antecedent is exactly the tag test. -/
theorem theory (Ξ : List (HF.Formula 5)) :
    Deriv (context Ξ) (tag.imp response) K 151 := by
  have h : D (context Ξ) active 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  rw [activeEq] at h
  rw [responseEq]
  exact (((Children.rowFrame Ξ).theoryAt 2 1 0).mp h).enlarge (max_le le_rfl le_rfl) (by decide)

theorem tagDepth : depth tag ≤ 800 := by
  rw [tag,Children.theoryTag,depth_rename]
  decide +kernel

theorem responseDepth : depth response ≤ 800 := by
  rw [responseEq,Children.answer,depth_rename]
  exact Line.satDepth

private theorem casesAt {p q : HF.Formula n}
    (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (yes : Deriv Γ (p.imp q) K 151)
    (no : Deriv (p.imp .bot :: Γ) q K d) :
    Deriv Γ q K (max 151 d + 16) := by
  let Δ := q.imp .bot :: Γ
  have f : Deriv (p :: Δ) (p.imp q) K 151 :=
    yes.weaken fun _ h => .tail _ (.tail _ h)
  have g : Deriv (p :: Δ) (q.imp .bot) 0 0 := .hyp (.tail _ List.mem_cons_self)
  have np := (g.mp (f.mp (.hyp List.mem_cons_self))).impI
  have t := (no.impI.weaken (Θ:=Δ) (fun _ h => .tail _ h)).mp np
  have r : Deriv Δ (q.imp .bot) 0 0 := .hyp List.mem_cons_self
  apply (r.mp t).impI.classical.enlarge
  · simp only [price,depth,K]
    omega
  · omega

theorem withoutTheory {Ξ : List (HF.Formula 5)} (h : Deriv (other Ξ) response K d) :
    Deriv (context Ξ) response K (max 151 d + 16) :=
  casesAt tagDepth responseDepth (theory Ξ) h

theorem ofOther {Ξ : List (HF.Formula 5)} (h : Deriv (other Ξ) response K (H-16)) :
    Deriv (context Ξ) response K H :=
  (withoutTheory h).enlarge le_rfl (by decide)

end Row
end Q5Bounds.Frontend.SetProof
end
