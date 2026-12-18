import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTag

/-! # Inversion of a vector lookup at a cons cell

The two decoded labels use the same pair of operands by injectivity of
arithmetic pairing. The successor branch reuses the graph which justified
the original entry. No induction over the external length is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open MP.Tag (openCode openTag cancel mapPair mapTag)
open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
open MP.Tag.Shell (injective)

private theorem readCons (C : MP.Context Γ U)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (reader : Pf Γ (MP.Tag.binary 1 c x z) 72) :
    Pf Γ (andF (.eq x a) (.eq z b)) (2^225) := by
  refine pad (openCode (e:=2^224+5000) (p:=andF (.eq x a) (.eq z b))
    (by decide) reader (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ l h j v _ ov iv
  rw [Line.rename_and,rename,rename]
  refine pad (openTag (e:=2^224+4000) (p:=andF (.eq (l x) (l a)) (.eq (l z) (l b)))
    (by decide) (mapTag h tag) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' l' h' _ _ ou
  have e := Force.comp h h'
  have B := C.map e
  have j := (cancel injective B (mapPair h' ov) ou).2
  have q := MP.Tag.changeOutput B j (mapPair h' iv)
  have pp := mapPair e pr
  obtain ⟨left,right⟩ := cancel injective B q pp
  rw [Line.rename_and,rename,rename]
  exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)

private theorem fixPath (C : MP.Context Γ U)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (reader : Pf Γ (MP.Tag.binary 1 c x z) 72) (r : Pf Γ (path g y i x z) 72) :
    Pf Γ (path g y i a b) (2^226) := by
  have u := readCons C tag pr reader
  have left := u.left (of_decide_eq_true rfl)
  have right := u.right (of_decide_eq_true rfl)
  have k (i : Fin n) : Pf Γ (.eq i i) (2^225+29) :=
    pad (Order.AtRank.refl (by decide) C.env i) (by decide)
  have h : Order.AtRank.Agree Strong.K Γ (Fin.cases g (four y i x z))
      (Fin.cases g (four y i a b)) (2^225+29) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨k g,k g⟩
    · exact ⟨k y,k y⟩
    · exact ⟨k i,k i⟩
    · exact ⟨pad left (by decide),Order.AtRank.symm (by decide) C.env left⟩
    · exact ⟨pad right (by decide),Order.AtRank.symm (by decide) C.env right⟩
  have sz := pathSize (0 : Fin 5) 1 2 3 4
  have u := Order.AtRank.congr C.env (path 0 1 2 3 4)
    (by unfold Strong.K; omega) _ _ h (by decide)
  rw [pathMap,pathMap] at u
  exact pad (ap u r) (by omega)

private theorem viewCons (C : MP.Context Γ U)
    (nc : Pf Γ (number c) 512) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (h : Pf Γ (history g y) 0) (entry : Pf Γ (entry g c i) 0) :
    Pf Γ (path g y i a b) (2^227) := by
  refine pad (openWhy (d:=2^226) (whyAt h nc ni entry)
    ((pathSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ l j x z _ _ reader v
  rw [pathMap]
  exact fixPath (C.map j) (mapTag j tag) (mapPair j pr) reader v

theorem cases (C : MP.Context Γ U) (nc : Pf Γ (number c) 512)
    (ni : Pf Γ (number i) 512) (tag : Pf Γ (tagged 1 c p) 0)
    (pr : Pf Γ (pairF a b p) 0) (h : Pf Γ (getF c i y) 0) (sm : depth Q ≤ 2000)
    (first : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (empty (f i)) 0 → Pf Δ (.eq (f a) (f y)) 0 → Pf Δ (rename f Q) d)
    (tail : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j, Pf Δ (number j) 0 → Pf Δ (successor j (f i)) 0 →
      Pf Δ (getF (f b) j (f y)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^230) := by
  refine pad (getOpen (d:=d+2^229) h sm ?_) (by omega)
  intro m Δ l e g u ent
  let v := path g (l y) (l i) (l a) (l b)
  let head := stop (l i) (l a) (l y)
  let rest := prev g (l i) (l b)
  have k := viewCons (C.map e) (MP.numMap e nc) (MP.numMap e ni)
    (mapTag e tag) (mapPair e pr) u ent
  have sm' : depth (rename l Q) ≤ 2000 := by rwa [depth_rename]
  have j := Force.comp e (Force.addContext Δ v)
  refine pad ((casesAt (Γ:=v :: Δ) (P:=head) (R:=rest) (Q:=rename l Q)
    (d:=d+500) (get List.mem_cons_self) ((pathSize ..).trans (by decide))
    (room (sm'.trans (by decide))) ?_ ?_).inlineProof k) (by omega)
  · let L := empty (l i)
    let R := HF.Formula.eq (l a) (l y)
    let Θ := head :: v :: Δ
    have r : Pf Θ head 0 := get List.mem_cons_self
    have t := first (Force.comp j (Force.comp (Force.addContext _ head)
      (Force.comp (Force.addContext Θ L) (Force.addContext (L :: Θ) R))))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have sz : price head ≤ Strong.K := of_decide_eq_true rfl
    exact pad ((t.inlineProof (extra L (r.right sz))).inlineProof (r.left sz)) (by omega)
  · have t := Force.comp j (Force.addContext _ rest)
    refine pad (openPrev (d:=d+200) (g:=g) (i:=l i) (b:=l b)
      (get List.mem_cons_self) sm' ?_) (by omega)
    intro m' Δ' l' j' k hk sk old
    have w := carry j' (extra rest (extra v u))
    rw [historyMap] at w
    have next := getWrite w old
    rw [Line.rename_comp]
    let R := getF (l' (l b)) k (l' (l y))
    have ans := tail (Force.comp t (Force.comp j' (Force.addContext Δ' R)))
      k (extra R hk) (extra R sk) (get List.mem_cons_self)
    exact pad (ans.inlineProof next) (by omega)
end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
