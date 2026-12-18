import Q5Bounds.Q5.Lower.Frontend.CodeGreatestRead

/-! # The set of codes belonging to some postfixed set -/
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

theorem give (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (good : Pf Γ (post P σ M G) 0) (inside : Pf Γ (.mem x G) 0) :
    Pf Γ (.mem x J) 61 := by
  have h := ap (postAt (s.trans (by decide)) good x) inside
  have z : price (step P σ M G x) ≤ K := by rw [price,depStep]; unfold K; omega
  have v : Pf Γ (andF (post P σ M G) (.mem x G)) 24 := by
    apply good.andI inside
    simp only [price,K,depth_and,depPost,depth]; omega
  have a : Pf Γ (somePost P σ M x) 36 := by
    apply Deriv.exI (p:=andF (post P (lift σ) M.succ 0) (.mem x.succ 0)) G
    · rw [Line.rename_and,renPost]
      exact v
    · simp only [price,K,depth_ex,depth_and,depPost,depth]; omega
  have incl := (directions (by rw [depEnvelope];omega) defn x).2
  rw [stepEnvelope] at incl
  refine ap incl ((h.left z).andI a ?_)
  simp only [price,K,somePost,depth_ex,depth_and,depPost,depth]; omega

theorem maximal (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0) :
    Pf Γ (largest P σ M J) 73 := by
  let A := post P (lift σ) M.succ 0
  let Δ := A :: Γ.map (rename Fin.succ)
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  let Θ := B :: Δ.map (rename Fin.succ)
  have i := Order.added A Γ
  have j := Order.added B Δ
  have u := carry (Force.comp i j) defn
  rw [renDefines] at u
  have v := carry j (get (u:=A) (d:=0) List.mem_cons_self)
  unfold A at v
  rw [renPost] at v
  have a : Pf Θ (.mem 0 J.succ.succ) 61 := give s u v (get List.mem_cons_self)
  unfold Θ Δ B A at a
  apply a.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,K,depth,depPost]; omega

theorem point (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (mon : Pf Γ (monotone P σ M) d) (ma : Pf Γ (largest P σ M J) 73)
    (inside : Pf Γ (.mem x J) 0) : Pf Γ (step P σ M J x) (d+128) := by
  have a := ap (directions (by rw [depEnvelope];omega) defn x).1 inside
  rw [stepEnvelope] at a
  have b : Pf Γ (somePost P σ M x) 51 := by
    apply a.right
    simp only [price,K,somePost,depth_ex,depth_and,depPost,depth]; omega
  let A := andF (post P (lift σ) M.succ 0) (.mem x.succ 0)
  have room : price A ≤ K := by
    simp only [A,price,K,depth_and,depPost,depth]; omega
  apply pad (b.exE (e:=d+80) (q:=step P σ M J x) ?_ ?_ ?_) (by omega)
  · rw [renStep]
    have i := Order.added A Γ
    have w := carry i mon
    have z := carry i ma
    rw [renMonotone] at w
    rw [renLargest] at z
    have a' : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
    have g := a'.left room
    have u := ap (maximalAt (s.trans (by decide)) z 0) g
    have v := ap (postAt (s.trans (by decide)) g x.succ) (a'.right room)
    exact pad (grow (s.trans (by decide)) w u v) (by omega)
  · simp only [price,K,depth_ex,depth_and,depPost,depth]; omega
  · rw [price,depStep]; unfold K; omega

theorem postJ (s : depth P ≤ 990) (defn : Pf Γ (defines (envelope P) σ M M J) 0)
    (mon : Pf Γ (monotone P σ M) d) (ma : Pf Γ (largest P σ M J) 73) :
    Pf Γ (post P σ M J) (d+144) := by
  have i := Order.added (.mem 0 J.succ) Γ
  have a := carry i defn
  have b := carry i mon
  have c := carry i ma
  rw [renDefines] at a
  rw [renMonotone] at b
  rw [renLargest] at c
  have t := point s a b c (x:=0) (get List.mem_cons_self)
  apply t.impI.allI.enlarge _ (by omega)
  simp only [price,K,depth,depStep]; omega
end Q5Bounds.Frontend.SetProof.Greatest
end
