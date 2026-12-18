import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagChain
/-! # Passing each of the three successor tests to addition by one -/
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

open private Difference.addOne
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferencePositive

theorem Chain.assumeAt (c : Chain Γ a M q D z s v u w d)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Chain Θ a M q D z s v u w 0 → Pf Θ Q h) : Pf Γ Q (d+h) := by
  let xs := [number a,number M,number q,number D,address a z,successor z s,
    prodF M s v,successor v u,prodF q u w,successor w D]
  have inc : Force.extend id Γ (xs ++ Γ) :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have row (j : Fin 10) : Pf (xs ++ Γ) (xs.get j) 0 :=
    get (List.mem_append_left _ (List.get_mem xs j))
  refine (go inc ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩).supplyAll le_rfl ?_
  simp only [xs,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨c.na,c.nM,c.nq,c.nD,c.addr,c.sz,c.ms,c.sv,c.qm,c.sw,fun _ h => get h⟩

theorem IndexRows.map (c : IndexRows Γ a l o i j p t z) (g : Force.extend f Γ Δ) :
    IndexRows Δ (f a) (f l) (f o) (f i) (f j) (f p) (f t) (f z) := by
  have eo := carry g c.eo
  have ei := carry g c.ei
  have ej := carry g c.ej
  have u := carry g c.first
  have v := carry g c.middle
  have w := carry g c.last
  rw [Line.rename_num] at eo ei ej
  rw [Line.rename_pair] at u v w
  exact ⟨num g c.na,num g c.nl,num g c.no,num g c.ni,num g c.nj,num g c.np,
    num g c.nt,num g c.nz,eo,ei,ej,u,v,w,carry g c.lt⟩

theorem rightGuard (p : Pf Γ (prodF x y z) 0) : Pf Γ (number y) 512 := by
  have h : Pf Γ (MulAdvance.product x y z) 0 := p
  have r := h.right (show price (MulAdvance.product x y z) ≤ Strong.K by
    rw [price,MulAdvance.productDepth]; decide)
  exact pad (r.left (by
    simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)) (by decide)

theorem outputGuard (p : Pf Γ (prodF x y z) 0) : Pf Γ (number z) 512 := by
  have q := Commutative.mulNumber (x:=x) (i:=y) (z:=z) (Γ:=prodF x y z :: Γ)
    (AddSeed.get List.mem_cons_self)
  exact (q.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p

theorem addAtOne (A : Base Γ) (e : Pf Γ (numeralF o 0) 0)
    (b : Pf Γ (successor o x) 24) (ny : Pf Γ (number y) 512)
    (s : Pf Γ (successor y z) 0) : Pf Γ (plus y x z) 8000 := by
  rw [numeralF] at e
  let xs := [empty o,successor o x,number y,successor y z]
  have inc : Force.extend id Γ (xs ++ Γ) :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have row (j : Fin 4) {k : Nat} : AddSeed.Pf (xs ++ Γ) (xs.get j) k :=
    AddSeed.get (List.mem_append_left _ (List.get_mem xs j))
  have data := (A.map inc).facts.data
  have base := Unpair.sumZero (x:=y) (i:=o) data.basis.env (row 2) (row 0)
  have u := Difference.addOne (x:=y) (t:=o) (u:=x) (j:=z) data base (row 1) (row 3)
  refine pad (u.supplyAll (e:=512) (show AddSeed.K ≤ Strong.K by decide) ?_) (by decide)
  simp only [xs,List.cons_append,List.nil_append,List.forall_mem_cons]
  exact ⟨pad e (by decide),pad b (by decide),ny,pad s (by decide),fun _ h => get h⟩

theorem pickUnit (A : Base Γ) (no : Pf Γ (number o) 0) (sm : depth Q ≤ 2^50)
    (go : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Pf Θ (number 0) 24 → Pf Θ (successor o.succ 0) 24 →
      Pf Θ (rename Fin.succ Q) h) : Pf Γ Q (h+800) := by
  let X := number o
  have v := DecoderArithmetic.Values.successorAt (x:=o)
    (A.map (Force.addContext Γ X)).facts.data (AddSeed.get List.mem_cons_self)
  have a := (v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof no
  refine pad (slot (h:=h) a (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Θ i nx sx _
  exact go i nx sx

theorem unitTest (e : Pf Γ (numeralF o 0) 0) (s : Pf Γ (successor o x) 24) :
    Pf Γ (numeralF x 1) 60 := by
  rw [numeralF] at e
  rw [numeralF,numeralF]
  exact Deriv.exI o ((pad e (show 0 ≤ 24 by decide)).andI s (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
