import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen

/-! # The universal tag in a decoder row

The literal nine supplies a member of the first coordinate of the pair.
Thus the child is strictly smaller than its parent. Use the same
literal and pair equation to open the universal branch of the parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged decoder unaryF)
open SetArithmetic (rename three)
open GraphKit (depth depth_ex)
open private Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {t y a : Fin n}

open AddSeed (Pf pad get) in
private theorem smallerTagged {j : Nat} (hj : j+1 ≤ 30) (A : Base Γ)
    (ny : Pf Γ (number y) 512) (tag : Pf Γ (numeralF t (j+1)) 0)
    (pair : Pf Γ (pairF t y a) 48) : Pf Γ (.mem y a) (2^224) := by
  let P := andF (numeralF 0 j) (successor 0 t.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have s := Recognize.numeralSize hj t
  rw [numeralF,depth_ex] at s
  have w : Pf Δ P 0 := get List.mem_cons_self
  have e := Values.bind Γ P
  have F := (A.map e).facts
  have h := AddAdvance.selfMember F.data.basis.env
    (pad (w.right (Values.fit (by omega))) (by decide))
  have p := Values.carry e pair
  rw [Line.rename_pair] at p
  have u := MP.Strict.pair F (Values.num e ny) h p
  rw [numeralF] at tag
  exact pad (tag.exE (p:=P) (q:=.mem y a) u (Values.room (by rw [depth_ex]; unfold P; omega))
    (of_decide_eq_true rfl)) (by decide)

open Strong (Pf pad extra)

theorem tagNine (A : Base Γ) (D : Fin n) (_nt : Pf Γ (number t) 512)
    (ny : Pf Γ (number y) 512) (t9 : Pf Γ (numeralF t 9) 0)
    (pair : Pf Γ (pairF t y a) 0) :
    Pf Γ (.mem y a) (2^228) ∧ Pf Γ (rename (three D a y) decoder.all) (2^228) := by
  constructor
  · let N := number y
    let T := numeralF t 9
    let R := pairF t y a
    let i := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) T)
      (Force.addContext (T :: N :: Γ) R))
    have h := smallerTagged (t:=t) (a:=a) (y:=y) (j:=8) (by decide) (A.map i)
      (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
      (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    have u := h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
    exact pad (((u.inlineProof (extra T (extra N pair))).inlineProof (extra N t9)).inlineProof ny)
      (by decide)
  · change Pf Γ (rename (three D a y) (unaryF 9)) _
    rw [MP.Tag.unaryEq]
    have p : Build Γ (tagged 9 a y) Strong.K 36 := by
      apply Build.one (d:=24) t
      rw [Line.rename_and,Line.rename_num,Line.rename_pair]
      exact (done t9).and (done pair)
    exact pad (p (Strong.fit ((MP.Tag.tagSize (by decide) a y).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
