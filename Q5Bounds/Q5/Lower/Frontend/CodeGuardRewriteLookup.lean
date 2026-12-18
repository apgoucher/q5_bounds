import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupDepth

/-! # The temporary lookup preserves unique live results

Compare the selected triple and the original lookup only under the
membership guard. Both occurrences of that guard are discharged, so
the result applies to every candidate, including in the empty default. -/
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

open private Line.rename_comp Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.onlyF
  from Q5Bounds.Q5.Lower.Frontend.TermRead

def raw (s i x : Fin n) := rename (three s i x) lookup

def originalOnly (U s i x : Fin n) :=
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.onlyF lookup U s i x

def atValue (L U s i x : Fin n) : HF.Formula n :=
  .imp (.mem x U) (iffF (tripleF L i s x) (raw s i x))

def law (L U s i : Fin n) : HF.Formula n :=
  .all (atValue L.succ U.succ s.succ i.succ 0)

def prior (L U s i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (law L.succ U.succ s.succ 0))

theorem renValue (f : Fin n → Fin m) :
    rename f (atValue L U s i x) = atValue (f L) (f U) (f s) (f i) (f x) := by
  have r : rename f (raw s i x) = raw (f s) (f i) (f x) := by
    rw [raw,Line.rename_comp,SetArithmetic.three_map]
    rfl
  rw [atValue,rename,iffF,Line.rename_and,rename,rename,rename,r]
  rfl

theorem renLaw (f : Fin n → Fin m) :
    rename f (law L U s i) = law (f L) (f U) (f s) (f i) := by
  rw [law,rename,renValue]
  rfl

theorem renPrior (f : Fin n → Fin m) :
    rename f (prior L U s i) = prior (f L) (f U) (f s) (f i) := by
  rw [prior,rename,rename,renLaw]
  rfl

theorem rawDepth (s i x : Fin n) : depth (raw s i x) = 188 :=
  (depth_rename ..).trans lookupDepth

theorem tripleDepth (L i s x : Fin n) : depth (tripleF L i s x) = 30 := rfl

theorem pointDepth (L s i x : Fin n) :
    depth (iffF (tripleF L i s x) (raw s i x)) = 192 := by
  simp only [iffDepth,tripleDepth,rawDepth]
  rfl

theorem lawDepth (L U s i : Fin n) : depth (law L U s i) = 194 := by
  simp only [law,atValue,depth,pointDepth]
  rfl

theorem priorDepth (L U s i : Fin n) : depth (prior L U s i) = 196 := by
  simp only [prior,depth,lawDepth]
  rfl

theorem underBinder (a : Deriv Γ (law L U s i) k d) :
    Deriv (lift Γ) (law L.succ U.succ s.succ i.succ) k d := by
  have b := a.subst Fin.succ
  rw [renLaw] at b
  exact b

theorem point (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (x : Fin n) :
    Bi (.mem x U :: Γ) (tripleF L i s x) (raw s i x) k (d+27) := by
  have c : price (law L U s i) ≤ k := by rw [price,lawDepth]; omega
  have v : Deriv Γ (atValue L U s i x) k (d+2) := by
    have t := a.allE x
    rw [renValue] at t
    exact t.enlarge (max_le le_rfl c) le_rfl
  have w : Deriv (.mem x U :: Γ) (atValue L U s i x) k (d+2) :=
    v.weaken fun _ h => .tail _ h
  have b : Deriv (.mem x U :: Γ) (iffF (tripleF L i s x) (raw s i x)) k (d+3) :=
    (w.mp (.hyp List.mem_cons_self)).enlarge (max_le le_rfl (Nat.zero_le _)) (by omega)
  have r : price (iffF (tripleF L i s x) (raw s i x)) ≤ k := by
    rw [price,pointDepth]; omega
  exact Bi.ofProofs (b.left r) (b.right r)

theorem only (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) (x : Fin n) :
    Bi Γ (onlyF L U s i x) (originalOnly U s i x) k (d+88) := by
  have rival := point (underBinder a) room 0
  have unique := (rival.imp (Bi.refl (.eq 0 x.succ))).guard.all
  have exactly := (point a room x).and (unique.push (.mem x U))
  exact exactly.guardAnd.pad (by omega)

theorem noResult (a : Deriv Γ (law L U s i) k d) (room : 1024 ≤ k) :
    Bi Γ (neg (ex (onlyF L.succ U.succ s.succ i.succ 0)))
      (neg (ex (originalOnly U.succ s.succ i.succ 0))) k (d+115) :=
  (only (underBinder a) room 0).ex.not

end Lookup

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
