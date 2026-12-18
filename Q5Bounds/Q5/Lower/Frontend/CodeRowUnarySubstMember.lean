import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstChange

/-! # Writing a field of the substitution table

Both the table parameter and the address may be decomposed at fresh
variables. Pair cancellation identifies every coordinate used in the
semantic field, including the arity and the substitution vector.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf get carry extra fit room ap pad)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap Address withAddressUpTo)
open MP.Tag (mapPair)
open private Line.rename_and Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {i U T D N v z x y p h r w N' v' z' x' y' : Fin n}

private theorem atCase (q : Address Γ j i z x y h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (hk : k ≤ 4)
    (en : Pf Γ (.eq N N') (2^225)) (ev : Pf Γ (.eq v v') (2^225))
    (src : Pf Γ (field j U T D N v z x y) d) :
    Pf Γ (atIndex k i U T D N' v') (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) hk ?_
  intro m Δ g e z' x' y' t
  refine withAddressUpTo (d:=max d (2^225)+3000)
    (p:=field k (g U) (g T) (g D) (g N') (g v') z' x' y') t hk
    ((fieldBound ..).trans (by decide)) ?_
  intro l Θ f j' h' r' w' t'
  rw [fieldMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : k = j
  · subst k
    have w := carry E src
    rw [fieldMap] at w
    obtain ⟨ez,ex,ey⟩ := Q.equal t' C'
    exact changeField C' w (carry E en) (carry E ev) ez ex ey
  have L := Rejection.Gate.Label.ofPair C' (pad Q.label (by decide))
    (pad Q.outer (by decide)) (by omega)
  have o := L.deny (Force.sameContext Θ) same (by omega) t'.label t'.outer
  let R := field k (f (g U)) (f (g T)) (f (g D)) (f (g N')) (f (g v')) (f z') (f x') (f y')
  have sz : depth R ≤ 196 := fieldBound k (f (g U)) (f (g T)) (f (g D))
    (f (g N')) (f (g v')) (f z') (f x') (f y')
  change Pf Θ R _
  apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
  simp only [Strong.K,price,depth]
  omega

theorem fieldsOf (q : Address Γ j i z x y h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (en : Pf Γ (.eq N N') (2^225)) (ev : Pf Γ (.eq v v') (2^225))
    (src : Pf Γ (field j U T D N v z x y) d) :
    Pf Γ (fields i U T D N' v') (max d (2^225)+3310) := by
  have t (k : Nat) (hk : k ≤ 4) := DecoderArithmetic.done (atCase q C hj hk en ev src)
  have b := (t 1 (by decide)).and ((t 0 (by decide)).and ((t 4 (by decide)).and
    ((t 2 (by decide)).and (t 3 (by decide)))))
  exact pad (b (fit ((fieldsSize i U T D N' v').trans (by decide)))) (by omega)

theorem memberOf (q : Address Γ j i z x y h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (pr : Pf Γ (pairF N v p) 48) (src : Pf Γ (field j U T D N v z x y) d) :
    Pf Γ (member i U T D p) (max d (2^225)+3320) := by
  let P := pairF 1 0 p.succ.succ
  let H := Γ.map (rename Fin.succ)
  have a : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have e := Force.comp a (Strong.bind H P)
  have C' := C.map e
  have u := mapPair e pr
  have b : Pf (P :: H.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  obtain ⟨en,ev⟩ := MP.Tag.cancel (u:=1) (v:=0) (z:=p.succ.succ) MP.Tag.Shell.injective C' u b
  have l := carry e src
  rw [fieldMap] at l
  have t : Pf (P :: H.map (rename Fin.succ))
      (fields i.succ.succ U.succ.succ T.succ.succ D.succ.succ 1 0) (max d (2^225) +3310) :=
    fieldsOf (N':=1) (v':=0) (q.map e) C' hj (pad en (by decide)) (pad ev (by decide)) l
  have sz := memberSize i U T D p
  apply t.impI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [member,depth] at sz
  simp only [depth,P] at sz ⊢
  unfold Strong.K
  omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
