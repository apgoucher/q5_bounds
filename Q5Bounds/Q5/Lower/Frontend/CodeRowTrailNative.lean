import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCases

/-! # Reading a nonterminal row of a certified path

Specialise the path law at the current index. Its existential witness
is both the operand named by the parent link and a marked entry.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_rename depth_and)
open Strong (Pf K ap extra get pad bind carry fit room)
open MP.Witness (link linkSmall)
open MP.Witness.Reach (pointMap diffMap onwardMap)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

namespace Native

def tag (k : Fin n) (j : Nat) := ex (andF (.eq 0 k.succ) (numeralF 0 j))

def pair (v x y : Fin n) := (Definable.Formula.eq (.var 2)
  (.pair (.var 1) (.var 0))).compile (Fin.cases y (two x v))

def edge (k v y : Fin n) := (Definable.edge 1 0 2).compile (Fin.cases v (two k y))

end Native

set_option maxHeartbeats 4000000 in
theorem nativeNext (E : Order.EqEnv Γ)
    (step : Pf Γ (MP.Witness.Reach.step t l M D) 96)
    (ni : Pf Γ (number i) 512) (mark : Pf Γ (DecoderArithmetic.Path.point i l M D) 512)
    (diff : Pf Γ ((HF.Formula.eq i t).imp .bot) 0) (size : price Q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (number y) 0 → Pf Δ (link (f i) y) 0 →
        Pf Δ (DecoderArithmetic.Path.point y (f l) (f M) (f D)) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (d+1000) := by
  have a := step.allE i
  rw [rename,Line.rename_number,rename,pointMap,rename,diffMap,onwardMap] at a
  have s : Pf Γ (.imp (number i) (.imp (DecoderArithmetic.Path.point i l M D)
      (.imp (MP.Witness.Reach.different i t) (MP.Witness.Reach.onward i l M D)))) 98 :=
    a.enlarge (max_le le_rfl (fit ((MP.Witness.Reach.sizes t l M D).2.trans (by decide)))) le_rfl
  have next := ap (ap (ap s ni) mark) (MP.Witness.Reach.apart E diff)
  let P := MP.Witness.Reach.hop i l M D
  let R := number (0 : Fin (n+1))
  let L := link i.succ 0
  let W := DecoderArithmetic.Path.point 0 l.succ M.succ D.succ
  let Θ := P :: Γ.map (rename Fin.succ)
  have h : Pf Θ (andF R (andF L W)) 0 := get List.mem_cons_self
  have c : depth (andF R (andF L W)) ≤ 2100 := MP.Witness.Reach.hopSize i l M D
  have u := h.left (fit (c.trans (by decide)))
  have z := h.right (fit (c.trans (by decide)))
  have sm : price (andF L W) ≤ K := by rw [depth_and] at c; exact fit (by omega)
  let g := Force.comp (bind Γ P) (Force.comp (Force.addContext Θ R)
    (Force.comp (Force.addContext (R :: Θ) L) (Force.addContext (L :: R :: Θ) W)))
  have b := body g 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have o := ((b.inlineProof (extra L (extra R (z.right sm)))).inlineProof
    (extra R (z.left sm))).inlineProof u
  exact pad (Deriv.exE (p:=P) (q:=Q) next o
    (Strong.room ((MP.Witness.Reach.onwardSize i l M D).trans (by decide))) size) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
