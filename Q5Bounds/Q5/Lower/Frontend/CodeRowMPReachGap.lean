import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPStrict

/-! # The difference between two address moduli

For i < j choose a positive gap t = S(d) with i + t = j. The index d
is below the common bound, so the multiple test can later use t.
Successor on the left and distributivity show that the difference of
the two moduli is M t. All three witnesses are passed to one body.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf get extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
open Values (carry)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Q : HF.Formula n} {i j d t p l si sj r s M D B : Fin n}

private theorem gapBelow (A : Base Γ) (nj : Pf Γ (number j) 512)
    (nl : Pf Γ (number l) 512) (st : Pf Γ (successor d t) 24)
    (a : Pf Γ (plus i t j) 24) (jl : Pf Γ (.mem j l) 0) : Pf Γ (.mem d l) (2^221) := by
  have F := A.facts
  have v := pad a (show 24 ≤ 48 by decide)
  have nt := (Difference.guards v).2
  have dt := AddAdvance.selfMember F.data.basis.env (pad st (by decide))
  have tj := Commutative.secondSum F.data F.compare F.left F.addInd F.ind F.difference v
  have dj := Strict.strictWeak F nt nj dt tj
  let P := HF.Formula.mem d j
  have g := F.map (Force.addContext Γ P)
  have b := Difference.trans (x:=d) g.data g.difference (extra P nj) (extra P nl)
    (get List.mem_cons_self) (pad (extra P jl) (by decide))
  exact pad (b.inlineProof dj) (by decide)

private theorem gapSum (A : Base Γ) (d₁ : Mod Γ M i si r D) (d₂ : Mod Γ M j sj s B)
    (a : Pf Γ (plus i t j) 24) (m : Pf Γ (prodF M t p) 24) :
    Pf Γ (plus D p B) (2^227) := by
  have F := A.facts
  have p₁ := F.mulAt (pad d₁.product (by decide))
  have p₂ := F.mulAt (pad m (by decide))
  have p₃ := F.mulAt (pad d₂.product (by decide))
  have l := Unpair.LeftProof.leftAddSmall F.data F.compare F.addInd
    (pad d₁.first (by decide)) (pad d₂.first (by decide)) (pad a (by decide))
  let X := plus si t sj
  let Y := prodF si M r
  let Z := prodF t M p
  let W := prodF sj M s
  let k := Force.comp (Force.addContext Γ X) (Force.comp (Force.addContext (X :: Γ) Y)
    (Force.comp (Force.addContext (Y :: X :: Γ) Z) (Force.addContext (Z :: Y :: X :: Γ) W)))
  have q := dist (x:=si) (y:=t) (u:=sj) (i:=M) (p:=r) (q:=p) (w:=s) (A.map k)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := (((q.inlineProof (extra Z (extra Y (extra X p₃)))).inlineProof
    (extra Y (extra X p₂))).inlineProof (extra X p₁)).inlineProof l
  let L := plus r p s
  have g := F.map (Force.addContext Γ L)
  have out := Unpair.LeftProof.leftAddSmall (i:=p) g.data g.compare g.addInd
    (pad (extra L d₁.last) (by decide)) (pad (extra L d₂.last) (by decide))
    (get List.mem_cons_self)
  exact pad (out.inlineProof z) (by decide)

theorem gap (A : Base Γ) (d₁ : Mod Γ M i si r D) (d₂ : Mod Γ M j sj s B)
    (ij : Pf Γ (.mem i j) 0) (jl : Pf Γ (.mem j l) 0) (nl : Pf Γ (number l) 512)
    (size : depth Q ≤ 200)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ d t p, Pf Δ (number d) 512 → Pf Δ (.mem d (f l)) 0 →
        Pf Δ (successor d t) 0 → Pf Δ (prodF (f M) t p) 0 →
        Pf Δ (plus (f D) p (f B)) 0 → Pf Δ (rename f Q) h) : Pf Γ Q (h+2^228) := by
  have a := Difference.forward A.facts.data A.facts.difference d₁.ni d₂.ni (pad ij (by decide))
  refine pad (Difference.takeGap (p:=Q) (e:=h+2^227+2^221+96) a size ?_) (by omega)
  intro m Δ f k d t nd st sum
  have F := A.map k
  have small := gapBelow F (Values.num k d₂.ni) (Values.num k nl) st sum (carry k jl)
  have nt := (Difference.guards (pad sum (show 24 ≤ 48 by decide))).2
  have nM := Ring.input (d₁.map k).product
  have pick := F.facts.data.mulAt nM nt
  refine pad (Values.pick (p:=rename f Q) (e:=h+2^227+2^221+48) Values.mulSize pick
    (by rw [depth_rename]; omega) ?_) (by omega)
  intro n' Θ g u p _ prod
  rw [Line.rename_comp]
  have m' : Pf Θ (prodF (g (f M)) (g t) p) 24 := prod
  have final := gapSum (F.map u) ((d₁.map k).map u) ((d₂.map k).map u) (Unpair.plusMap u sum) m'
  let L := HF.Formula.mem (g d) (g (f l))
  let S := successor (g d) (g t)
  let M' := prodF (g (f M)) (g t) p
  let R := plus (g (f D)) p (g (f B))
  let e := Force.comp (Force.addContext Θ L) (Force.comp (Force.addContext (L :: Θ) S)
    (Force.comp (Force.addContext (S :: L :: Θ) M') (Force.addContext (M' :: S :: L :: Θ) R)))
  have nd' := Values.num (Force.comp u e) nd
  have z := body (Force.comp (Force.comp k u) e) (g d) (g t) p
    (pad nd' (by decide))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((((z.inlineProof (extra M' (extra S (extra L final)))).inlineProof
    (extra S (extra L m'))).inlineProof (extra L (Values.succMap u st))).inlineProof
    (carry u small)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
