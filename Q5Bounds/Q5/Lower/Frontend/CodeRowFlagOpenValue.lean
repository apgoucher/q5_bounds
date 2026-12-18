import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit
/-! # Opening the full product in the native marked-address test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {M q D s v u w : Fin n}

open MP.Witness.Reach.Pure (address addressMap)
open MP.Witness.Reach (num)

private theorem finishValue (A : Base Γ) (c : Chain Γ a M q D z s v u w 0)
    (r : IndexRows Γ a s o i j p t z)
    (nx : Pf Γ (number x) 24) (one : Pf Γ (successor o x) 24)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      ValueRows Θ a M q D o i j p t z s v u w x → Pf Θ Q h) :
    Pf Γ Q (8000+h) := by
  let rows := [number v,number u,number w,number x,numeralF x 1,
    plus z x s,plus v x u,plus w x D]
  let Δ := rows ++ Γ
  have inc : Force.extend id Γ Δ :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have row (j : Fin 8) : Pf Δ (rows.get j) 0 := get (List.mem_append_left _ (List.get_mem rows j))
  have n := c.map inc
  have z₀ := go inc ⟨r.map inc,n.nM,n.nq,n.nD,row 0,row 1,row 2,row 3,row 4,row 5,n.ms,row 6,n.qm,row 7⟩
  have nv := outputGuard c.ms
  have nw := outputGuard c.qm
  refine z₀.supplyAll le_rfl ?_
  simp only [Δ,rows,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad nv (by decide),pad (rightGuard c.qm) (by decide),pad nw (by decide),
    pad nx (by decide),pad (unitTest r.eo one) (by decide),
    addAtOne A r.eo one (pad r.nz (by decide)) c.sz,addAtOne A r.eo one nv c.sv,
    addAtOne A r.eo one nw c.sw,fun _ hk => get hk⟩

/-- All of the original multiplication witnesses are retained. The
three successor operations share the same unit, chosen in the final
scope from the outer zero witness of the address. -/
theorem openValue (A : Base Γ) (na : Pf Γ (number a) 512)
    (nD : Pf Γ (number D) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 48)
    (v : Pf Γ (value a M q D) 572) (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ o i j p t z s v u w x,
      ValueRows Δ (f a) (f M) (f q) (f D) o i j p t z s v u w x →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+2^227) := by
  refine pad (openChain (h:=4096+((8000+h+800)+10000)) A na nD nM nq v sm ?_) (by omega)
  intro k Θ g b z s v u w c
  have B := A.map b
  refine c.assumeAt ?_
  intro Ω e r
  have C := B.map e
  refine openAddress C (pad r.na (by decide)) (rightGuard r.ms) r.sz r.addr
    (by rw [depth_rename];exact sm) ?_
  intro l Λ f j o i i' p t idx
  have E := C.map j
  refine pickUnit E idx.no (by simp only [depth_rename];exact sm) ?_
  intro Τ h₀ nx sx
  have z₀ := Force.comp j h₀
  refine finishValue (x:=0) (E.map h₀) (r.map z₀) (idx.map h₀) nx sx ?_
  intro Φ h₁ rows
  have fin := Force.comp (Force.comp b e) (Force.comp z₀ h₁)
  rw [Line.rename_comp,Line.rename_comp]
  have out := body fin o.succ i.succ i'.succ p.succ t.succ
    (f z).succ (f s).succ (f v).succ (f u).succ (f w).succ 0 rows
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
