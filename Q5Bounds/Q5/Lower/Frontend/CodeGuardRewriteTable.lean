import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteRead

/-! # Applying the guarded comparison to a term table row

The selected lookup supplies a single universal formula. Numericity
of the members of i allows that same formula to provide the history
premise, with no induction on an external term. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GuardRewrite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open CodeInduction
open Source.Forcing.Arithmetic.Test.Terms (lookup recursion)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open SetArithmetic (two three)
open DecoderLookup
namespace Lookup
variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {L U s g i x : Fin n}

def atStack (L U s : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (law L.succ U.succ s.succ 0))

def table (L U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (atStack L.succ U.succ 0))

def lower (i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (number 0))

theorem renStack (f : Fin n → Fin m) :
    rename f (atStack L U s) = atStack (f L) (f U) (f s) := by
  rw [atStack,rename,rename,renLaw]
  rfl

theorem stackDepth (L U s : Fin n) : depth (atStack L U s) = 196 := by
  simp only [atStack,depth,numberDepth,lawDepth]
  rfl

theorem tableDepth (L U : Fin n) : depth (table L U) = 198 := by
  simp only [table,depth,stackDepth]
  rfl

theorem live (a : Deriv Γ (table L U) k d) (h : Deriv Γ (.mem s U) k d)
    (room : 1024 ≤ k) : Deriv Γ (atStack L U s) k (d+3) := by
  have c : price (table L U) ≤ k := by rw [price,tableDepth]; omega
  have f := a.allE s
  rw [rename,renStack] at f
  exact (f.mp h).enlarge (max_le (max_le le_rfl c) le_rfl) (by omega)

theorem atIndex (a : Deriv Γ (atStack L U s) k d) (h : Deriv Γ (number i) k e)
    (room : 1024 ≤ k) : Deriv Γ (law L U s i) k (max d e+3) := by
  have c : price (atStack L U s) ≤ k := by rw [price,stackDepth]; omega
  have f := a.allE i
  rw [rename,renLaw] at f
  exact (f.mp h).enlarge (max_le (max_le le_rfl c) le_rfl) (by omega)

theorem below (a : Deriv Γ (atStack L U s) k d) (h : Deriv Γ (lower i) k e)
    (room : 1024 ≤ k) : Deriv Γ (prior L U s i) k (max d e+10) := by
  let V := HF.Formula.mem 0 i.succ
  have c : price (atStack L U s) ≤ k := by rw [price,stackDepth]; omega
  have r : price (lower i) ≤ k := by simp only [lower,price,depth,numberDepth]; omega
  have u : Deriv (V :: lift Γ) (.imp (number 0) (law L.succ U.succ s.succ 0)) k (d+2) :=
    (a.fresh.enlarge (max_le le_rfl c) le_rfl).weaken fun _ t => .tail _ t
  have v : Deriv (V :: lift Γ) (.imp V (number 0)) k (e+2) :=
    (h.fresh.enlarge (max_le le_rfl r) le_rfl).weaken fun _ t => .tail _ t
  apply (u.mp (v.mp (.hyp List.mem_cons_self))).impI.allI.enlarge
  · simp only [V,price,depth,lawDepth]
    omega
  · omega

theorem fromTable (a : Deriv Γ (table L U) k d) (h : Deriv Γ (.mem s U) k d)
    (m : Deriv Γ (number i) k d) (b : Deriv Γ (lower i) k d)
    (room : 1024 ≤ k) (x : Fin n) :
    Bi Γ (readF L U s i x) (original.satF U s i x) k (d+304) := by
  have t := live a h room
  have j := atIndex t m room
  have f := below t b room
  exact (read (j.enlarge le_rfl (by omega : _ ≤ d+13))
    (f.enlarge le_rfl (by omega)) room x).pad (by omega)

theorem row {T : Fin n} (a : Deriv Γ (table L U) k d) (h : Deriv Γ (.mem s U) k d)
    (m : Deriv Γ (number i) k d) (b : Deriv Γ (lower i) k d)
    (v : Deriv Γ (iffF (tripleF T i s x) (readF L U s i x)) k d)
    (room : 1024 ≤ k) :
    Deriv Γ (iffF (tripleF T i s x) (original.satF U s i x)) k (d+331) := by
  have y := (Bi.refl (tripleF T i s x)).iff (fromTable a h m b room x)
  have r : price (.imp (iffF (tripleF T i s x) (readF L U s i x))
      (iffF (tripleF T i s x) (original.satF U s i x))) ≤ k := by
    simp only [price,depth,iffDepth,tripleDepth,readDepth,originalDepth]
    omega
  exact (y.use v r).enlarge le_rfl (by omega)

end Lookup

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
