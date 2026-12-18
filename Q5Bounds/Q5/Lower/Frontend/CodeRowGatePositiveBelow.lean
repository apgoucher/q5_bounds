import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveKey
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine

/-! # Strict child bounds for every positive parser tag

The pairing function need only dominate each component weakly. The
outer pairing is strict in its second coordinate, because its first
coordinate is a successor. We apply this to the actual payload of the
parser, using its right guard for the intermediate number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open MP.Witness.Reach (Base)
open private Rejection.smallerTagged from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n j k : Nat} {Γ : List (HF.Formula n)} {U D a x y t r : Fin n}

open AddSeed (Pf get extra pad) in
private theorem dropPair (A : Base Γ) (hj : j+1 ≤ 30)
    (na : Pf Γ (number a) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t (j+1)) 0) (outer : Pf Γ (pairF t r a) 48)
    (inner : Pf Γ (pairF x y r) 48) :
    Pf Γ (andF (.mem x a) (.mem y a)) (2^226) := by
  let N := number r
  have B := A.map (Force.addContext Γ N)
  have nr : Pf (N :: Γ) (number r) 512 := get List.mem_cons_self
  have lt := Rejection.smallerTagged hj B nr (extra N tag) (extra N outer)
  have p := Commutative.pair B.facts (extra N ny) (extra N inner)
  have l := MP.Strict.weakStrict B.facts nr (extra N na) p.1 lt
  have h := MP.Strict.weakStrict B.facts nr (extra N na) p.2 lt
  have u := l.andI h (of_decide_eq_true rfl)
  exact pad (u.inlineProof (MP.Strict.rightGuard outer)) (by decide)

open Strong (Pf get extra pad)

private theorem bounds (A : Base Γ) (hj : j+1 ≤ 30)
    (na : Pf Γ (number a) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t (j+1)) 24) (outer : Pf Γ (pairF t r a) 24)
    (inner : Pf Γ (pairF x y r) 24) :
    Pf Γ (andF (.mem x a) (.mem y a)) (2^227) := by
  let N := number a
  let M := number y
  let T := numeralF t (j+1)
  let O := pairF t r a
  let I := pairF x y r
  have h := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) M)
    (Force.comp (Force.addContext (M :: N :: Γ) T)
      (Force.comp (Force.addContext (T :: M :: N :: Γ) O)
        (Force.addContext (O :: T :: M :: N :: Γ) I))))
  have u := dropPair (t:=t) (r:=r) (a:=a) (x:=x) (y:=y) (A.map h) hj
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have b := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have b₁ := b.inlineProof (extra O (extra T (extra M (extra N inner))))
  have b₂ := b₁.inlineProof (extra T (extra M (extra N outer)))
  have b₃ := b₂.inlineProof (extra M (extra N tag))
  exact pad ((b₃.inlineProof (extra N ny)).inlineProof na) (by decide)

theorem Key.below (K : Key Γ U D a x y k) :
    Pf Γ (.mem x a) (2^228) ∧ Pf Γ (.mem y a) (2^228) := by
  have h := K.op
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have p := K.parse
  rw [MP.Tag.binaryEq] at p
  have u : Pf Γ (andF (.mem x a) (.mem y a)) (2^227+96) := by
    refine pad (MP.Tag.openCode (e:=2^227) (by omega) p
      (p:=andF (.mem x a) (.mem y a)) (of_decide_eq_true rfl) ?_) (by decide)
    intro m Δ f j v s tag outer inner
    have M := (K.map j).ctx
    have A : Base Δ := by
      refine ⟨M.facts,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact M.facts.data.seed
      · exact M.laws z l
    rw [Line.rename_and]
    cases k with
    | zero => omega
    | succ l => exact bounds A (j:=l) (by omega) ((K.map j).top) (K.map j).right tag outer inner
  exact ⟨pad (u.left (of_decide_eq_true rfl)) (by decide),
    pad (u.right (of_decide_eq_true rfl)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
