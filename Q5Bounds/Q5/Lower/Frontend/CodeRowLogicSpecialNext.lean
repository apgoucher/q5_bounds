import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialFactor
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialSweep

/-! # Adjoining exactly the next marked modulus -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem extend (A : Base Γ) (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Common l M) 0) (nv : Pf Γ (number v) 512) (t : Pf Γ (Stage l M H r v) 0)
    (rl : Pf Γ (.mem r l) 0) (rh : Pf Γ (.mem r H) 0) :
    Pf Γ (product l M H j) (2^232+2^229+20000) := by
  refine pad (pickProduct (d:=2^232+2^229+15000) A nr nm nj sj nv
    ((product.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e z D w b nw p
  have c := carry e h
  have u := carry e t
  rw [Common.map] at c
  rw [Stage.map] at u
  rw [product.map]
  have g := Stage.multiply (A.map e) b c (Values.num e nl) (Values.num e nv)
    p (carry e rl) (carry e rh) u
  exact pad (product.intro nw g) (by decide)

private theorem tick (A : Base Γ) (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Common l M) 0) (nv : Pf Γ (number v) 512) (t : Pf Γ (Stage l M H r v) 0) :
    Pf Γ (product l M H j) (2^232+2^229+30000) := by
  let P := Mark H r l
  let N := P.imp .bot
  let L := HF.Formula.mem r l
  let R := HF.Formula.mem r H
  let e := Force.comp (Force.addContext Γ L) (Force.addContext (L::Γ) R)
  have w := extend (l:=l) (H:=H) (r:=r) (A.map e) (Values.num e nl) (Values.num e nm)
    (Values.num e nr) (Values.num e nj) (Values.succMap e sj) (extra R (extra L h))
    (Values.num e nv) (extra R (extra L t)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have y := w.weaken (Θ:=R::L::P::Γ) (by
    intro u i
    rcases List.mem_cons.mp i with rfl|i
    · exact List.mem_cons_self
    rcases List.mem_cons.mp i with rfl|i
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ i)))
  have a : Pf (P::Γ) P 0 := get List.mem_cons_self
  have positive := (y.inlineProof (extra L (a.right (of_decide_eq_true rfl)))).inlineProof
    (a.left (of_decide_eq_true rfl))
  have negative := product.intro (extra N nv) (Stage.skip (A.map (Force.addContext Γ N))
    (extra N sj) (extra N t) (get List.mem_cons_self))
  have split : Pf Γ (orF P N) 2 :=
    (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have s : depth (product l M H j) ≤ 200 := by
    have := Entry.size M.succ.succ.succ.succ.succ H.succ.succ.succ.succ.succ
      j.succ.succ.succ.succ.succ (0 : Fin (n+1)).succ.succ.succ.succ 3 2 1 0
    simp only [product,Stage,depth_ex,depth_and,AddAdvance.numDepth,depth]
    omega
  exact pad (Unpair.splitAt split positive negative (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) s) (by decide)

theorem product.next (A : Base Γ) (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512) (sj : Pf Γ (successor r j) 0)
    (h : Pf Γ (Common l M) 0) (u : Pf Γ (product l M H r) 0) :
    Pf Γ (product l M H j) (2^232+2^229+1000000) := by
  let N := number (0 : Fin (n+1))
  let T := Stage l.succ M.succ H.succ r.succ 0
  let R := andF N T
  let Θ := R :: Γ.map (rename Fin.succ)
  let e := Force.comp (Values.bind Γ R) (Force.addContext Θ T)
  have a : Pf Θ R 0 := get List.mem_cons_self
  have t : depth T ≤ 200 := Stage.size ..
  have cost : price R ≤ AddSeed.K := fit (by
    simp only [R,N,depth_and,AddAdvance.numDepth]
    omega)
  have y := carry e h
  rw [Common.map] at y
  have w := tick (H:=H.succ) (v:=0) (A.map e) (Values.num e nl) (Values.num e nm)
    (Values.num e nr) (Values.num e nj) (Values.succMap e sj) y
    (pad (extra T (a.left cost)) (by decide)) (get List.mem_cons_self)
  have z : Pf Θ (rename Fin.succ (product l M H j)) (2^232+2^229+30024) := by
    rw [product.map]
    exact (w.inlineProof (a.right cost)).enlarge le_rfl (by decide)
  exact pad (u.exE (p:=R) (q:=product l M H j) z
    (room ((product.size ..).trans (by decide)))
    (room ((product.size ..).trans (by decide)))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
