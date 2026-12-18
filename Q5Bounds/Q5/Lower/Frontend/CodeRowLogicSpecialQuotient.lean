import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBuild

/-! # Bounded quotient witnesses at an arithmetic table address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Logic.Finite (Stage Bit Mark)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {U H N c h L : Fin n} {insert form : Bool}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

/-- An opened modulus is a positive number. The quotient in a proof of
divisibility therefore belongs to the successor of the product, regardless of
the ambient bound used to check the arithmetic report. -/
theorem withQuotient (A : Base Γ) (m : Mod Γ M i s u B)
    (sc : AddSeed.Pf Γ (successor v c) 0) (hit : Pf Γ (Div B v) e)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ y, AddSeed.Pf Δ (number y) 0 →
        AddSeed.Pf Δ (.mem y (f c)) 0 → AddSeed.Pf Δ (prodF y (f B) (f v)) 0 →
        Pf Δ (rename f q) d) : Pf Γ q (max e (d+2^222)+48) := by
  let N := number (0 : Fin (n+1))
  let P := prodF B.succ 0 v.succ
  let R := andF N P
  let Θ := R :: Γ.map (rename Fin.succ)
  let Λ := P :: N :: Θ
  let a := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) P))
  have t : Pf Θ R 0 := get List.mem_cons_self
  have rt : price R ≤ Strong.K := fit (by
    simp only [R,N,P,depth_and,AddAdvance.numDepth,Unpair.prodDepth]; decide)
  have ny : AddSeed.Pf Λ N 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have eq : AddSeed.Pf Λ P 0 := AddSeed.get List.mem_cons_self
  let F := (A.map a).facts
  let h := m.map a
  have nu := Commutative.mulNumber (AddSeed.pad h.product (by decide))
  have b := Commutative.bound F.data F.compare F.left F.addInd F.ind F.difference
    (AddSeed.pad ny (by decide)) nu (AddSeed.pad h.last (by decide)) (AddSeed.pad eq (by decide))
  have small := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad (Values.succMap a sc) (by decide)) 0).2 b
  have nb := AddAdvance.isSuccNumber F.data.basis.env nu (AddSeed.pad h.last (by decide))
  let X := number B.succ
  have swap : AddSeed.Pf Λ (prodF 0 B.succ v.succ) (600 + 2^220) := by
    let W := F.map (Force.addContext Λ X)
    exact (Commutative.mul W.data W.compare W.left W.addInd W.ind
      (AddSeed.get (p:=X) List.mem_cons_self) (AddSeed.extra X (AddSeed.pad ny (by decide)))
      (AddSeed.extra X (AddSeed.pad eq (by decide)))).inlineProof nb
  let S := HF.Formula.mem 0 c.succ
  let T := prodF 0 B.succ v.succ
  let u := Force.comp (Force.addContext Λ S) (Force.addContext (S::Λ) T)
  have y := body (Force.comp a u) 0 (Values.num u ny) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have z := (y.inlineProof (extra S (swap.enlarge (by decide) le_rfl))).inlineProof
    (small.enlarge (by decide) le_rfl)
  have out : Pf Θ (rename Fin.succ q) (d+2^222) := by
    exact pad ((z.inlineProof (extra N (t.right rt))).inlineProof (t.left rt)) (by omega)
  exact hit.exE (p:=R) (q:=q) out
    (room ((divSizeSmall ..).trans (by decide))) (by unfold price Strong.K; omega)

/-- Reversing the order of the two factors recovers the divisibility bit. -/
theorem toDiv (A : Base Γ) (m : Mod Γ M i s u B)
    (ny : AddSeed.Pf Γ (number y) 512) (eq : AddSeed.Pf Γ (prodF y B v) 48) :
    Pf Γ (Div B v) (2^221) := by
  let F := A.facts
  have nu := Commutative.mulNumber (AddSeed.pad m.product (by decide))
  have nb := AddAdvance.isSuccNumber F.data.basis.env nu (AddSeed.pad m.last (by decide))
  let X := number B
  let W := F.map (Force.addContext Γ X)
  have swap := (Commutative.mul W.data W.compare W.left W.addInd W.ind
    (AddSeed.extra X ny) (AddSeed.get (p:=X) List.mem_cons_self)
    (AddSeed.extra X eq)).inlineProof nb
  exact (MP.Witness.Reach.Pure.divIntro ny swap).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
