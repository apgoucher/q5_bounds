import Q5Bounds.Q5.Lower.Frontend.CodeGreatestEnvelope

/-! # The envelope is a fixed point

Separate the image of the envelope and prove that image postfixed.
Maximality gives precisely the missing inclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem subsetImage (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (good : Pf Γ (post P σ M J) (d+144)) : Pf Γ (sub J D) (d+154) := by
  have i := Order.added (.mem 0 J.succ) Γ
  have a := carry i defn
  have b := carry i good
  rw [renDefines] at a
  rw [renPost] at b
  have u := ap (postAt (s.trans (by decide)) b 0) (get (d:=0) List.mem_cons_self)
  have v := ap (directions (s.trans (by decide)) a 0).2 u
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

theorem postImage (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (mon : Pf Γ (monotone P σ M) d) (inc : Pf Γ (sub J D) (d+154)) :
    Pf Γ (post P σ M D) (d+164) := by
  have i := Order.added (.mem 0 D.succ) Γ
  have a := carry i defn
  have b := carry i mon
  have c := carry i inc
  rw [renDefines] at a
  rw [renMonotone] at b
  rw [renSub] at c
  have p := ap (directions (s.trans (by decide)) a 0).1 (get (d:=0) List.mem_cons_self)
  have q := grow (s.trans (by decide)) b c p
  apply q.impI.allI.enlarge _ (by omega)
  simp only [price,K,depth,depStep]; omega

theorem equation (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (good : Pf Γ (post P σ M J) (d+144)) (rev : Pf Γ (sub D J) (d+165)) :
    Pf Γ (defines P σ M J J) (d+198) := by
  let A := step P (lift σ) M.succ J.succ 0
  have i := Order.added A Γ
  have a := carry i defn
  have b := carry i rev
  rw [renDefines] at a
  rw [renSub] at b
  have u := ap (directions (s.trans (by decide)) a 0).2 (get (d:=0) List.mem_cons_self)
  have w := ap (subAt b 0) u
  have back : Pf (Γ.map (rename Fin.succ)) (A.imp (.mem 0 J.succ)) (d+170) := by
    apply w.impI.enlarge _ (by omega)
    simp only [A,price,K,depth,depStep]; omega
  have p := good.subst Fin.succ
  rw [renPost] at p
  have front := postAt (s.trans (by decide)) p 0
  have cap : price (iffF (.mem 0 J.succ) A) ≤ K := by
    simp only [A,iffF,price,K,depth,depth_and,depStep]; omega
  have q := front.andI back cap
  apply q.allI.enlarge _ (by omega)
  simp only [A,price,K,depth,depth_and,depStep]; omega

theorem fixed (s : depth P ≤ 990) (defn : Pf Γ (defines P σ M J D) 0)
    (mon : Pf Γ (monotone P σ M) d) (ma : Pf Γ (largest P σ M J) 73)
    (good : Pf Γ (post P σ M J) (d+144)) : Pf Γ (packet P σ M J) (d+222) := by
  have pd := postImage s defn mon (subsetImage s defn good)
  have rev : Pf Γ (sub D J) (d+165) :=
    pad (ap (maximalAt (s.trans (by decide)) ma D) pd) (by omega)
  apply pad ((equation s defn good rev).andI ma ?_) (by omega)
  simp only [price,K,depth_and,depLargest,depDefines]; omega

theorem build (a : k ≤ 8) (s : depth P ≤ 990) (lo : Order.closed n (PathSeparate.sepF P) ∈ Γ)
    (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (mon : Pf Γ (monotone P σ M) d) : Pf Γ (packet P σ M J) (d+270) := by
  have ma := maximal s defn
  have good := postJ s defn mon ma
  have sep := separate a (s.trans (by decide)) lo σ M J
  apply pad (sep.exE (e:=d+222) (q:=packet P σ M J) ?_ ?_ ?_) (by omega)
  · rw [renPacket]
    have i := Order.added (defines P (lift σ) M.succ J.succ 0) Γ
    have b := carry i mon
    have c := carry i ma
    have r := carry i good
    rw [renMonotone] at b
    rw [renLargest] at c
    rw [renPost] at r
    exact fixed s (D:=0) (get List.mem_cons_self) b c r
  · rw [price,depth_ex,depDefines]; unfold K; omega
  · rw [price,depPacket]; unfold K; omega
end Q5Bounds.Frontend.SetProof.Greatest
end
