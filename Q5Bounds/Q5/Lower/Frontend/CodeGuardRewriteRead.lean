import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteLookup

/-! # Rewriting an internal term reading using only guarded lookup

The original and shortened expressions share every child test and
every history entry. A comparison below i is needed once, inside the
universal quantifier defining a history. -/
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

open Source.Forcing (SyntaxStep)

abbrev original := recursion lookup (fun _ _ : Unit => False)

theorem step (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (g x : Fin n) :
    Bi Γ (stepF L U s g i x) (original.formula U s g i x) k (d+198) := by
  have base := (only a room x).or ((Bi.refl (empty x)).and (noResult a room))
  let C := rename (two i.succ 0) child
  have fallback := (Bi.refl (neg (ex C))).and base
  have select := (Bi.refl (ex (andF C (entry g.succ 0 x.succ)))).or fallback
  exact ((Bi.refl (.mem x U)).and select).pad (by omega)

theorem equation (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (g : Fin n) :
    Bi Γ (matchesF L U s g i)
      (.all (iffF (entry g.succ i.succ 0) (original.formula U.succ s.succ g.succ i.succ 0)))
      k (d+233) := by
  have b := step (underBinder a) room g.succ 0
  exact ((Bi.refl (entry g.succ i.succ 0)).iff b).all.pad (by omega)

theorem atEarlier (a : Deriv Γ (prior L U s i) k d) (room : 1024 ≤ k) :
    Deriv (.mem 0 i.succ :: lift Γ) (law L.succ U.succ s.succ 0) k (d+3) := by
  have c : price (prior L U s i) ≤ k := by rw [price,priorDepth]; omega
  have b : Deriv (.mem 0 i.succ :: lift Γ)
      (.imp (.mem 0 i.succ) (law L.succ U.succ s.succ 0)) k (d+2) :=
    (a.fresh.enlarge (max_le le_rfl c) le_rfl).weaken fun _ t => .tail _ t
  exact (b.mp (.hyp List.mem_cons_self)).enlarge (max_le le_rfl (Nat.zero_le _)) (by omega)

theorem history (a : Deriv Γ (prior L U s i) k d) (room : 1024 ≤ k) (g : Fin n) :
    Bi Γ (histF L U s g i) (original.historyF U s g i) k (d+251) :=
  (equation (atEarlier a room) room g.succ).guard.all

theorem read (a : Deriv Γ (law L U s i) k d) (b : Deriv Γ (prior L U s i) k d)
    (room : 1024 ≤ k) (x : Fin n) :
    Bi Γ (readF L U s i x) (original.satF U s i x) k (d+291) := by
  have y := b.subst Fin.succ
  rw [renPrior] at y
  have h := history y room 0
  have z := step (underBinder a) room 0 x.succ
  exact (h.and z).ex.pad (by omega)

theorem originalOnlyDepth (U s i x : Fin n) : depth (originalOnly U s i x) = 197 := by
  change depth (andF (.mem x U) (andF (raw s i x)
    (.all (.imp (.mem 0 U.succ) (.imp (raw s.succ i.succ 0) (.eq 0 x.succ)))))) = _
  simp only [depth_and,depth,rawDepth]
  rfl

theorem originalStepDepth (U s g i x : Fin n) :
    depth (original.formula U s g i x) = 212 := by
  have z : depth (empty x) = 2 := rfl
  change depth (andF (.mem x U)
    (orF (ex (andF (rename (two i.succ 0) child) (entry g.succ 0 x.succ)))
      (andF (.imp (ex (rename (two i.succ 0) child)) .bot) (orF (originalOnly U s i x)
        (andF (empty x) (.imp (ex (originalOnly U.succ s.succ i.succ 0)) .bot)))))) = _
  simp only [depth_and,orDepth,depth_ex,depth_rename,childDepth,entryDepth,
    originalOnlyDepth,z,depth]
  rfl

theorem originalDepth (U s i x : Fin n) : depth (original.satF U s i x) = 224 := by
  simp only [SyntaxStep.satF,SyntaxStep.historyF,depth_ex,depth_and,depth,
    entryDepth,originalStepDepth]
  rfl

theorem readRoom (L U s i x : Fin n) :
    price (.imp (readF L U s i x) (original.satF U s i x)) = 924 := by
  simp only [price,depth,readDepth,originalDepth]
  rfl

/-- Both implications stay at the exact base rank. -/
theorem compare (a : Deriv Γ (law L U s i) k d) (b : Deriv Γ (prior L U s i) k d)
    (room : 1024 ≤ k) (x : Fin n) :
    Deriv Γ (.imp (readF L U s i x) (original.satF U s i x)) k (d+291) ∧
    Deriv Γ (.imp (original.satF U s i x) (readF L U s i x)) k (d+291) := by
  have h := read a b room x
  have c : rank k (readF L U s i x) (original.satF U s i x) ≤ k := by
    rw [rank,readRoom]
    omega
  exact ⟨h.forward.enlarge c le_rfl,h.backward.enlarge c le_rfl⟩

end Lookup

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
