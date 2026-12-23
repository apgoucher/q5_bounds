import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNative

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
open MP.Witness.Reach (same)
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_number Line.rename_num Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i t l M D k v x y : Fin n} {Q : HF.Formula n}

namespace Native

theorem take {P : HF.Formula (n+1)} (h : Pf Γ (guard P) 0)
    (small : depth (guard P) ≤ 800) (size : price Q + 64 ≤ K)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ P 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+96) := by
  let R := number (0 : Fin (n+1))
  let T := andF R P
  let Θ := T :: Γ.map (rename Fin.succ)
  have t : Pf Θ T 0 := get List.mem_cons_self
  have c : price T ≤ K := by rw [DecoderArithmetic.Path.guard,depth_ex] at small; exact fit (by unfold T R; omega)
  have b := body (Force.comp (bind Γ T) (Force.comp (Force.addContext Θ R)
    (Force.addContext (R :: Θ) P))) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a := (b.inlineProof (extra R (t.right c))).inlineProof (t.left c)
  exact pad (Deriv.exE (p:=T) (q:=Q) h a (Strong.room (small.trans (by decide))) size) (by omega)

theorem inside {P : HF.Formula (n+1)} (small : depth (guard P) ≤ 800) :
    depth P ≤ 800 := by rw [DecoderArithmetic.Path.guard,depth_ex,depth_and] at small; omega

theorem lifted {f : Fin n → Fin m} (size : price Q + 64 ≤ K) : price (rename f Q)+64 ≤ K := by
  rwa [price,depth_rename]

theorem fields {P R : HF.Formula n} (h : Pf Γ (andF P R) 0)
    (small : depth (andF P R) ≤ 800)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ P 0 → Pf Δ R 0 → Pf Δ Q d) : Pf Γ Q (d+48) := by
  have c := fit (small.trans (by decide))
  have b := body (Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) R))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((b.inlineProof (extra P (h.right c))).inlineProof (h.left c)) (by omega)

end Native

theorem nativeRead (h : Pf Γ (link i y) 0) (size : price Q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h k v, Pf Δ (number h) 0 → Pf Δ (number k) 0 → Pf Δ (number v) 0 →
        Pf Δ (Recognize.shape (f i) h k v) 0 → Pf Δ (Native.edge k v (f y)) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (d+500) := by
  let P := andF (Recognize.shape i.succ.succ.succ 2 1 0) (Native.edge 1 0 y.succ.succ.succ)
  have small : depth (guard (guard (guard P))) ≤ 800 := linkSmall i y
  have a := Native.inside small
  have b := Native.inside a
  refine pad (Native.take (d:=d+240) h small size ?_) (by omega)
  intro Δ u nh p
  refine Native.take (d:=d+144) p a (Native.lifted size) ?_
  intro Θ v nk q
  refine Native.take (d:=d+48) q b (Native.lifted (Native.lifted size)) ?_
  intro Λ w nv r
  refine Native.fields r (Native.inside b) ?_
  intro Ω c shape edge
  have h1 := carry (Force.comp v (Force.comp w c)) nh
  have h2 := carry (Force.comp w c) nk
  have h3 := carry c nv
  rw [Line.rename_number] at h1 h2 h3
  rw [Line.rename_comp,Line.rename_comp]
  exact body (Force.comp u (Force.comp v (Force.comp w c))) 2 1 0 h1 h2 h3 shape edge

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
