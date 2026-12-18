import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuant
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter

/-! # The quantified agreement condition on distant variable indices -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

theorem farRead (p : Pf Γ (far k T s t z) d)
    (nx : Pf Γ (number x) 0) (out : Pf Γ ((HF.Formula.mem x z).imp .bot) 0)
    (sh : Pf Γ (shift k x y) 0) :
    Pf Γ (pairOf T s t x y) (d+20) := by
  have sz := farSize k T s t z
  have a := (p.allE x).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at a
  have b := (a.allE y).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    simp only [far,depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp] at b
  simp only [rename,Line.rename_number,shiftMap,pairOfMap] at b
  exact pad (ap (ap (ap b nx) out) sh) (by omega)

theorem pairRead (p : Pf Γ (pairOf T s t x y) d)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (ta : Pf Γ (tagged 0 a x) 0) (tb : Pf Γ (tagged 0 b y) 0) :
    Pf Γ (same T s t a b) (d+20) := by
  have sz := pairOfSize T s t x y
  have l := (p.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at l
  have r := (l.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    simp only [pairOf,depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp] at r
  simp only [rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,
    Line.rename_num,Line.rename_pair,sameMap] at r
  exact pad (ap (ap (ap (ap r na) nb) ta) tb) (by omega)

theorem farIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ x y, Pf Δ (number x) 0 →
    Pf Δ ((HF.Formula.mem x (g z)).imp .bot) 0 → Pf Δ (shift k x y) 0 →
    Pf Δ (pairOf (g T) (g s) (g t) x y) d) :
    Pf Γ (far k T s t z) (d+14) := by
  let X := number (1 : Fin (n+2))
  let Y := (HF.Formula.mem (1 : Fin (n+2)) z.succ.succ).imp .bot
  let Z := shift k (1 : Fin (n+2)) 0
  let H := Γ.map (rename Fin.succ)
  let K := X :: H.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Force.comp (Strong.bind H X)
    (Force.comp (Force.addContext K Y) (Force.addContext (Y::K) Z)))
  have h := go j 1 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u : depth Z ≤ 7 := by cases k <;> exact of_decide_eq_true rfl
  have sm := pairOfSize T.succ.succ s.succ.succ t.succ.succ 1 0
  change Pf _ (pairOf T.succ.succ s.succ.succ t.succ.succ 1 0) _ at h
  apply h.impI.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,X,Y,Strong.K,DecoderLookup.numberDepth]
  omega

theorem pairIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ a b, Pf Δ (number a) 0 → Pf Δ (number b) 0 →
    Pf Δ (tagged 0 a (g x)) 0 → Pf Δ (tagged 0 b (g y)) 0 →
    Pf Δ (same (g T) (g s) (g t) a b) d) :
    Pf Γ (pairOf T s t x y) (d+16) := by
  let X := number (1 : Fin (n+2))
  let Y := number (0 : Fin (n+2))
  let P := tagged 0 (1 : Fin (n+2)) x.succ.succ
  let Q := tagged 0 (0 : Fin (n+2)) y.succ.succ
  let H := Γ.map (rename Fin.succ)
  let K := X :: H.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Force.comp (Strong.bind H X)
    (Force.comp (Force.addContext K Y) (Force.comp (Force.addContext (Y::K) P)
      (Force.addContext (P::Y::K) Q))))
  have h := go j 1 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have l : depth P ≤ 150 := tagSmall 0 (by decide) 1 x.succ.succ
  have r : depth Q ≤ 150 := tagSmall 0 (by decide) 0 y.succ.succ
  apply h.impI.impI.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,X,Y,Strong.K,DecoderLookup.numberDepth,sameSize]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
