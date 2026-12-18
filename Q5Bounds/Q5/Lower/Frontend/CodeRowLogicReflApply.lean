import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMatch

/-! # Introducing and applying the comparison rows and term equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

theorem rowUse (h : Pf Γ (row insert form U T D x z a b) d)
    (w : Pf Γ (aligned insert U T x z s t) e) :
    Pf Γ (payload form U T D s t a b) (max d e+10) := by
  have sz := rowSize insert form U T D x z a b
  have u := (h.allE s).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  rw [row,depth] at sz
  have v := (u.allE t).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,alignedMap,payloadMap] at v
  exact pad (ap v w) (by omega)

theorem rowIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ s t,
    Pf Δ (aligned insert (g U) (g T) (g x) (g z) s t) 0 →
    Pf Δ (payload form (g U) (g T) (g D) s t (g a) (g b)) d) :
    Pf Γ (row insert form U T D x z a b) (d+10) := by
  let P := aligned insert U.succ.succ T.succ.succ x.succ.succ z.succ.succ 1 0
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H P)
  have a₁ := body j 1 0 (get List.mem_cons_self)
  have sz := rowSize insert form U T D x z a b
  apply a₁.impI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [row,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

theorem sameUse {j : Nat} (h : Pf Γ (same T s t a b) d)
    (r : Pf Γ (tripleF T a s u) e) (k : Pf Γ (tripleF T b t v) j) :
    Pf Γ (.eq u v) (max d (max e j)+10) := by
  have n := (h.allE u).enlarge (max_le le_rfl (fit ((sameSize T s t a b).le.trans (by decide)))) le_rfl
  rw [rename] at n
  have w := (n.allE v).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename,GuardRewrite.Lookup.tripleDepth];decide))) le_rfl
  rw [Line.rename_comp,rename,tripleMap,rename,tripleMap,rename] at w
  exact pad (ap (ap w r) k) (by omega)

theorem sameIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ u v,
    Pf Δ (tripleF (g T) (g a) (g s) u) 0 → Pf Δ (tripleF (g T) (g b) (g t) v) 0 →
    Pf Δ (.eq u v) d) :
    Pf Γ (same T s t a b) (d+12) := by
  let P := tripleF T.succ.succ a.succ.succ s.succ.succ 1
  let Q := tripleF T.succ.succ b.succ.succ t.succ.succ 0
  let H := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ H := by
    intro p hp
    rw [← Line.rename_comp]
    exact List.mem_map_of_mem (List.mem_map_of_mem hp)
  have j := Force.comp i (Force.comp (Force.addContext H P) (Force.addContext (P::H) Q))
  have h := body j 1 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply h.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [P,Q,price,Strong.K,depth,GuardRewrite.Lookup.tripleDepth]
  decide

theorem freeIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i a, Pf Δ (number i) 0 → Pf Δ (number a) 0 →
    Pf Δ (tagged 1 a i) 0 → Pf Δ (same (g T) (g s) (g t) a a) d) :
    Pf Γ (free T s t) (d+14) := by
  let P := number (0 : Fin (n+1))
  let Q := number (0 : Fin (n+2))
  let R := tagged 1 (0 : Fin (n+2)) 1
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have u := body e 1 0 (extra R (Strong.raise Q (get List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := tagSmall 1 (by decide) (0 : Fin (n+2)) 1
  apply u.impI.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,R,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

theorem holeIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ a, Pf Δ (number a) 0 →
    Pf Δ (tagged 0 a (g z)) 0 → Pf Δ (same (g T) (g s) (g t) a (g x)) d) :
    Pf Γ (hole true T s t z x) (d+8) := by
  let P := number (0 : Fin (n+1))
  let Q := tagged 0 (0 : Fin (n+1)) z.succ
  let H := P :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.addContext H Q)
  have u := body e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := tagSmall 0 (by decide) (0 : Fin (n+1)) z.succ
  apply u.impI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

theorem zeroBound (h : Pf Γ (empty z) 0) (T s t : Fin n) : Pf Γ (bound T s t z) 24 := by
  let B := HF.Formula.mem 0 z.succ
  let E := (variableAt 0 T.succ s.succ t.succ 0).imp .bot
  have eq : Pf (B :: Γ.map (rename Fin.succ)) (empty z.succ) 0 := Strong.raise B h
  have bad : Pf (B :: Γ.map (rename Fin.succ)) .bot 3 :=
    ((eq.allE 0).mp (Deriv.hyp (p:=B) List.mem_cons_self)).enlarge
      (of_decide_eq_true rfl) le_rfl
  have sz := varSize 0 (by decide) T.succ s.succ t.succ 0
  apply (extra E bad).impI.classical.impI.allI.enlarge _ (by decide)
  simp only [E,B,price,Strong.K,depth]
  omega

theorem zeroAlign (h : Pf Γ (empty z) 0)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (sameFree : Pf Γ (free T s t) d) (slot : Pf Γ (hole insert T s t z x) e) :
    Pf Γ (aligned insert U T x z s t) (max d e+8400) := by
  have out := (done l).and ((done r).and ((done sameFree).and
    ((done (zeroBound h T s t)).and (done slot))))
  exact pad (out (fit ((alignedSize ..).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
