import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagDivisor

/-! # Reusing and recovering a reach witness in the strong decoder

The range of the bounded existential is the search limit, not the
table length. Opening it again needs no assumptions on the limit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (modulus modulusMap)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_prod Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a l i s M u z q v D L : Fin n}
open Strong (Pf pad extra get carry room fit bind)
open MP.Witness.Reach (openMul)
open MP.Witness.Reach.Pure (divSize divMap)

structure Limit (Γ : List (HF.Formula n)) (v D L : Fin n) : Prop where
  bound : Pf Γ (number L) 512
  dividend : Pf Γ (number D) 512
  step : Pf Γ (successor v D) 48
  inside : Pf Γ (.mem D L) 48

theorem Limit.map (b : Limit Γ v D L) (i : Force.extend f Γ Δ) :
    Limit Δ (f v) (f D) (f L) := by
  have h := carry i b.step
  exact ⟨MP.Witness.Reach.num i b.bound, MP.Witness.Reach.num i b.dividend,
    h,carry i b.inside⟩

private theorem narrow (A : Base Γ) (b : Limit Γ v D L)
    (h : Pf Γ (modulus a M u) 24) (pr : Pf Γ (prodF u q v) 2000)
    (nq : Pf Γ (number q) 512) : Pf Γ (row a M v L) (2^224) := by
  let N := number L
  let Y := number D
  let S := successor v D
  let U := HF.Formula.mem D L
  let H := modulus a M u
  let P := prodF u q v
  let C := number q
  let j := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N :: Γ) Y)
    (Force.comp (Force.addContext (Y :: N :: Γ) S) (Force.addContext (S :: Y :: N :: Γ) U)))
  let G := U :: S :: Y :: N :: Γ
  let k := Force.comp (Force.addContext G H) (Force.comp (Force.addContext (H :: G) P)
    (Force.addContext (P :: H :: G) C))
  have proof := bounded (a:=a) (M:=M) (u:=u) (v:=v) (q:=q) (L:=L) (D:=D)
    (A.map (Force.comp j k))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have out := proof.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have wk : ∀ p ∈ Γ, p ∈ G := fun _ b => .tail _ (.tail _ (.tail _ (.tail _ b)))
  have raw := ((out.inlineProof (extra P (extra H (nq.weaken wk)))).inlineProof
    (extra H (pr.weaken wk))).inlineProof (h.weaken wk)
  have ret := ((raw.inlineProof (extra S (extra Y (extra N b.inside)))).inlineProof
    (extra Y (extra N b.step))).inlineProof (extra N b.dividend)
  exact pad (ret.inlineProof b.bound) (by decide)

theorem produce (A : Base Γ) (b : Limit Γ v D L)
    (h : Pf Γ (DecoderArithmetic.Path.divides a M v) d) :
    Pf Γ (row a M v L) (max d (2^224+147)+48) := by
  let c := DecoderArithmetic.Path.factor a.succ M.succ v.succ
  let g := c :: Γ.map (rename Fin.succ)
  have i := bind Γ c
  have t : Pf g c 0 := get List.mem_cons_self
  have hc := divSize a M v
  have s : price c ≤ Strong.K := by
    change depth (ex c) ≤ 1200 at hc
    rw [depth_ex] at hc
    exact fit (by omega)
  refine h.exE (p:=c) ?_ (Strong.room (hc.trans (by decide)))
    (Strong.room ((rowSize a M v L).trans (by decide)))
  rw [rowMap]
  let u := row a.succ M.succ v.succ L.succ
  refine openMul (p:=u) (x:=0) (a:=a.succ) (M:=M.succ) (v:=v.succ) (e:=2^224)
    (A.map i) (t.right s) ((rowSize ..).trans (by decide)) ?_
  intro m Δ f j m' eq p
  unfold u
  rw [rowMap]
  exact narrow ((A.map i).map j) ((b.map i).map j) eq p
    (pad (MP.Witness.Reach.num j (t.left s)) (by decide))

private theorem recover (A : Base Γ) (h : Pf Γ (modulus a M u) 24)
    (p : Pf Γ (prodF q u v) 24) (nq : Pf Γ (number q) 24) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^228) := by
  let H := modulus a M u
  let P := prodF q u v
  let N := number q
  let j := Force.comp (Force.addContext Γ H) (Force.comp (Force.addContext (H :: Γ) P)
    (Force.addContext (P :: H :: Γ) N))
  have ret := restore (a:=a) (M:=M) (u:=u) (q:=q) (v:=v) (A.map j)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have expanded := ret.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((expanded.inlineProof (extra P (extra H nq))).inlineProof (extra H p)).inlineProof h)
    (by decide)

theorem consume (A : Base Γ) (h : Pf Γ (row a M v L) d) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (max d (2^228+48)+48) := by
  let B := andF (Probe.ltAt 0 L.succ) (result a.succ M.succ v.succ 0)
  let C := andF (number 0) B
  let j := bind Γ C
  let G := C :: Γ.map (rename Fin.succ)
  have t : Pf G C 0 := get List.mem_cons_self
  have sz := rowSize a M v L
  have c : depth C ≤ 600 := by
    change depth (ex C) ≤ 600 at sz
    rw [depth_ex] at sz; omega
  have s := fit (c.trans (by decide))
  have s' : price B ≤ Strong.K := by
    rw [show C = andF (number 0) B from rfl,depth_and] at c
    exact fit (by omega)
  have y := (t.right s).right s'
  let U := andF (modulus a.succ.succ M.succ.succ 0) (prodF 1 0 v.succ.succ)
  have r := resultSize a.succ M.succ v.succ 0
  have l : price U ≤ Strong.K := by
    change depth (ex U) ≤ 550 at r
    rw [depth_ex] at r; exact fit (by omega)
  let g := bind G U
  have x : Pf (U :: G.map (rename Fin.succ)) U 0 := get List.mem_cons_self
  refine h.exE (p:=C) ?_ (Strong.room (sz.trans (by decide))) (Strong.room ((divSize ..).trans (by decide)))
  rw [divMap]
  refine y.exE (p:=U) (e:=2^228) (q:=DecoderArithmetic.Path.divides a.succ M.succ v.succ) ?_ (Strong.room (r.trans (by decide))) (Strong.room ((divSize ..).trans (by decide)))
  rw [divMap]
  exact recover ((A.map j).map g) (x.left l) (x.right l) (MP.Witness.Reach.num g (t.left s))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
