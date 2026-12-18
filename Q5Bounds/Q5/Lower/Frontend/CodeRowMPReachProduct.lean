import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachSyntax
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnit
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCases

/-! The dividend witnessing insertion is the child's modulus times
the old dividend. Produce it by arithmetic totality. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf pad)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open DecoderArithmetic.Values
open private DecoderArithmetic.Values.equation from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnit

def result (v y M : Fin n) := ex (andF (number 0) (DecoderArithmetic.Path.product v.succ y.succ M.succ 0))

theorem resultMap (f : Fin n → Fin m) (v y M : Fin n) :
    rename f (result v y M) = result (f v) (f y) (f M) := by
  rw [result,Line.rename_ex,Line.rename_and,Line.rename_number,prodMap]
  rfl

theorem resultSize (v y M : Fin n) : depth (result v y M) ≤ 2200 := by
  have u := depth_rename (three v y M) (result (0 : Fin 3) 1 2)
  rw [resultMap] at u
  exact u.le.trans (by decide +kernel)

private theorem short (v y M : Fin n) : depth (result v y M) ≤ 4000 :=
  (resultSize v y M).trans (by decide)

theorem give (A : Data Γ) (ny : Pf Γ (number y) 512) (nM : Pf Γ (number M) 512)
    (nv : Pf Γ (number v) 512) : Pf Γ (result v y M) 4288 := by
  apply A.address ny (short _ _ _)
  intro m Δ f i o c B
  rw [resultMap]
  apply pickSucc (e:=4048) (A.map i) (pad B.2.2.1 (by decide)) (short _ _ _)
  intro l Θ g j a na cs
  rw [resultMap]
  have ij := Force.comp i j
  have h := (A.map ij).mulAt (num ij nM) (pad na (by decide))
  apply pick (e:=4000) mulSize h (short _ _ _)
  intro k Λ u s b nb mul
  rw [resultMap]
  have i₀ := Force.comp ij s
  apply pickSucc (e:=3952) (A.map i₀) (pad nb (by decide)) (short _ _ _)
  intro q Ξ t e z nz ms
  rw [resultMap]
  have i₁ := Force.comp i₀ e
  have p := (A.map i₁).mulAt (pad nz (by decide)) (num i₁ nv)
  apply pick (e:=3904) mulSize p (short _ _ _)
  intro w Φ l' r d nd out
  rw [resultMap]
  have i₂ := Force.comp i₁ r
  have s₂ := Force.comp s (Force.comp e r)
  have cc := succMap s₂ cs
  have cm := relMap (Force.comp e r) mul
  have cz := succMap r ms
  have eq := DecoderArithmetic.Values.equation (A.map i₂).basis.env (B.map (Force.comp j s₂))
    cc cm cz out
  have ret : Build Φ (result (l' (t (u (g (f v))))) (l' (t (u (g (f y)))))
      (l' (t (u (g (f M)))))) AddSeed.K 1016 := by
    apply Build.one (d:=1004) d
    rw [Line.rename_and,Line.rename_number,prodMap]
    exact (done nd).and eq
  exact pad (ret (fit (short _ _ _))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end

/-! Isolate the arithmetic of a single factor insertion. All the
registered numerical laws remain available below every binder. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

structure Base (Γ : List (HF.Formula n)) : Prop where
  facts : DecoderArithmetic.Commutative.Facts Γ
  closed : ∀ u ∈ NumberSetup.seed :: laws, Order.closed n u ∈ Γ

theorem Base.map (B : Base Γ) (i : Force.extend f Γ Δ) : Base Δ :=
  ⟨B.facts.map i, fun u hu => DecoderArithmetic.Values.closedMap i (B.closed u hu)⟩

theorem Base.eq (B : Base Γ) : Order.EqEnv Γ := B.facts.data.basis.env.toEqEnv

theorem num (i : Force.extend f Γ Δ) (h : Pf Γ (number a) d) :
    Pf Δ (number (f a)) d := carry i h

theorem marked (i : Force.extend f Γ Δ) (h : Pf Γ (DecoderArithmetic.Path.point a l M v) d) :
    Pf Δ (DecoderArithmetic.Path.point (f a) (f l) (f M) (f v)) d := by
  have g := carry i h
  rw [pointMap] at g
  exact g

structure Scale (Γ : List (HF.Formula n)) (y M v w : Fin n) : Prop where
  base : Base Γ
  ny : Pf Γ (number y) 512
  nM : Pf Γ (number M) 512
  nv : Pf Γ (number v) 512
  nw : Pf Γ (number w) 512
  mul : Pf Γ (DecoderArithmetic.Path.product v y M w) 48

theorem Scale.map (S : Scale Γ y M v w) (i : Force.extend f Γ Δ) :
    Scale Δ (f y) (f M) (f v) (f w) := by
  have k := carry i S.mul
  rw [prodMap] at k
  exact ⟨S.base.map i,num i S.ny,num i S.nM,num i S.nv,num i S.nw,k⟩

def Growth := ∀ {n : Nat} {Γ : List (HF.Formula n)} {y t l : Fin n},
    Base Γ → Pf Γ (number y) 512 → Pf Γ (number t) 512 → Pf Γ (number l) 512 →
    Pf Γ (.mem y t) 48 → Pf Γ (DecoderArithmetic.Path.bound t l) 144 → Pf Γ (DecoderArithmetic.Path.bound y l) (2^234)

def Push := ∀ {n : Nat} {Γ : List (HF.Formula n)} {y M v w a : Fin n},
    Scale Γ y M v w → Pf Γ (number a) 512 → Pf Γ (DecoderArithmetic.Path.divides a M v) 160 →
    Pf Γ (DecoderArithmetic.Path.divides a M w) (2^234)

def Pull := ∀ {n : Nat} {Γ : List (HF.Formula n)} {y M v w a l : Fin n},
    Scale Γ y M v w → Pf Γ (number l) 512 → Pf Γ (DecoderArithmetic.Path.multiple l M) 48 →
    Pf Γ (DecoderArithmetic.Path.bound y l) 144 → Pf Γ (number a) 512 → Pf Γ (DecoderArithmetic.Path.bound a l) 160 →
    Pf Γ ((HF.Formula.eq a y).imp .bot) 256 → Pf Γ (DecoderArithmetic.Path.divides a M w) 160 →
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^234)

structure Update (Γ : List (HF.Formula n)) (y l M v w : Fin n) : Prop where
  scale : Scale Γ y M v w
  nl : Pf Γ (number l) 512
  common : Pf Γ (DecoderArithmetic.Path.multiple l M) 48
  low : Pf Γ (DecoderArithmetic.Path.bound y l) 144

theorem Update.map (U : Update Γ y l M v w) (i : Force.extend f Γ Δ) :
    Update Δ (f y) (f l) (f M) (f v) (f w) := by
  have b := carry i U.low
  have c := carry i U.common
  rw [DecoderArithmetic.Path.boundMap] at b
  rw [DecoderArithmetic.Path.multipleMap] at c
  exact ⟨U.scale.map i,num i U.nl,c,b⟩

theorem pointCost (a l M v : Fin n) : price (DecoderArithmetic.Path.point a l M v) ≤ Strong.K :=
  fit ((sizes a l M v).1.trans (by decide))

theorem Update.insert (U : Update Γ y l M v w) :
    Pf Γ (DecoderArithmetic.Path.point y l M w) 600 := by
  have b : Build Γ (DecoderArithmetic.Path.divides y M w) Strong.K 548 := by
    apply Build.one (d:=536) v
    rw [DecoderArithmetic.Path.factor,Line.rename_and,Line.rename_number,prodMap]
    exact (done U.scale.nv).and (done U.scale.mul)
  exact pad (((done U.low).and b) (pointCost y l M w)) (by decide)

theorem Update.push (U : Update Γ y l M v w) (P : Push) (na : Pf Γ (number a) 512)
    (old : Pf Γ (DecoderArithmetic.Path.point a l M v) 128) : Pf Γ (DecoderArithmetic.Path.point a l M w) (2^234+24) := by
  have h := pointCost a l M v
  have g := P U.scale na (pad (old.right h) (by decide))
  exact (old.left h).andI g (pointCost a l M w)

theorem Update.pull (U : Update Γ y l M v w) (P : Pull) (na : Pf Γ (number a) 512)
    (new : Pf Γ (DecoderArithmetic.Path.point a l M w) 128) (neq : Pf Γ (different a y) 0) :
    Pf Γ (DecoderArithmetic.Path.point a l M v) (2^234+24) := by
  have h := pointCost a l M w
  have g := P U.scale U.nl U.common U.low na (pad (new.left h) (by decide))
    (unequal U.scale.base.eq neq) (pad (new.right h) (by decide))
  exact (new.left h).andI g (pointCost a l M v)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end

/-! Discharge the universal last clause by splitting on the old endpoint. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

theorem send (nb : Pf Γ (number b) 512) (h : Pf Γ (link a b) 12000)
    (g : Pf Γ (DecoderArithmetic.Path.point b l M w) (2^234+24)) :
    Pf Γ (onward a l M w) (2^234+84) := by
  have t : Build Γ (onward a l M w) Strong.K (2^234+84) := by
    apply Build.one (d:=2^234+72) b
    rw [hopMap]
    exact (done nb).and ((done h).and (done g))
  exact t (fit ((onwardSize a l M w).trans (by decide)))

theorem upgrade (U : Update Γ y l M v w) (P : Push)
    (h : Pf Γ (onward a l M v) (2^234+32)) :
    Pf Γ (onward a l M w) (2^234+132) := by
  let p := hop a l M v
  have g := bind Γ p
  have z : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := hopSize a l M v
  have k₁ : price p ≤ Strong.K := fit (k.trans (by decide))
  have k₂ : price (andF (link a.succ 0) (DecoderArithmetic.Path.point 0 l.succ M.succ v.succ)) ≤ Strong.K := by
    rw [hop,depth_and] at k
    exact fit (by omega)
  have b := (U.map g).push P (a:=0) (pad (z.left k₁) (by decide))
    (pad ((z.right k₁).right k₂) (by decide))
  have f := send (a:=a.succ) (b:=0) (pad (z.left k₁) (by decide))
    (pad ((z.right k₁).left k₂) (by decide)) b
  refine h.exE (p:=p) (q:=onward a l M w) (e:=2^234+84) ?_
    (room ((onwardSize a l M v).trans (by decide))) (room ((onwardSize a l M w).trans (by decide)))
  rw [onwardMap]
  exact f

theorem advance (U : Update Γ y l M v w) (P : Push) (Q : Pull)
    (edge : Pf Γ (link t y) 0) (old : Pf Γ (step t l M v) 96)
    (na : Pf Γ (number a) 512) (ha : Pf Γ (DecoderArithmetic.Path.point a l M w) 128)
    (neq : Pf Γ (different a y) 0) : Pf Γ (onward a l M w) (2^234+164) := by
  have E := U.scale.base.eq
  refine splitEq (a:=a) (t:=t) (d:=2^234+132) ?_ ?_ (onwardSize _ _ _ _)
  · let p := HF.Formula.eq a t
    have k : Pf (p :: Γ) p 0 := get List.mem_cons_self
    exact pad (send (extra p U.scale.ny) (moveLink (E.push p) k (extra p edge))
      (pad (extra p U.insert) (by decide))) (by decide)
  · let p := (HF.Formula.eq a t).imp .bot
    have h := U.pull Q na ha neq
    have c := old.allE a
    rw [rename,Line.rename_number,rename,pointMap,rename,diffMap,onwardMap] at c
    have s : Pf Γ (.imp (number a) (.imp (DecoderArithmetic.Path.point a l M v) (.imp (different a t)
        (onward a l M v)))) 98 :=
      c.enlarge (max_le le_rfl (fit ((sizes t l M v).2.trans (by decide)))) le_rfl
    have g : Pf (p :: Γ) p 0 := get List.mem_cons_self
    have b := ap (extra p (ap (ap s na) h)) (apart (E.push p) g)
    exact upgrade (U.map (Force.addContext Γ p)) P (pad b (by decide))

theorem advanceAll (U : Update Γ y l M v w) (P : Push) (Q : Pull)
    (edge : Pf Γ (link t y) 0) (old : Pf Γ (step t l M v) 96) :
    Pf Γ (step y l M w) (2^234+174) := by
  let p := number (0 : Fin (n+1))
  let q := DecoderArithmetic.Path.point 0 l.succ M.succ w.succ
  let r := different 0 y.succ
  let H := p :: Γ.map (rename Fin.succ)
  have i := Force.comp (bind Γ p) (Force.comp (Force.addContext H q) (Force.addContext (q :: H) r))
  have e := carry i edge
  have s := carry i old
  rw [linkMap] at e
  rw [stepMap] at s
  have g := advance (a:=0) (U.map i) P Q e s (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have small := (sizes y l M w).2
  apply g.impI.impI.impI.allI.enlarge _ le_rfl
  change depth (HF.Formula.all (p.imp (q.imp (r.imp (onward 0 l.succ M.succ w.succ))))) ≤ 2000 at small
  simp only [price,depth,Strong.K,Function.comp_apply,id_eq] at small ⊢
  omega

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end

/-! Open the old reach certificate and use the new dividend at the
same limit and common DecoderArithmetic.Path.multiple. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen
open DecoderArithmetic (choose)
open private DecoderArithmetic.Path.guarded from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

theorem dividend (B : Base Γ) (ny : Pf Γ (number y) 512)
    (nM : Pf Γ (number M) 512) (nv : Pf Γ (number v) 512) :
    Pf Γ (result v y M) 5824 := by
  have i := Force.addContext Γ (number y)
  have j := Force.addContext (number y :: Γ) (number M)
  have k := Force.addContext (number M :: number y :: Γ) (number v)
  have b := B.map (Force.comp i (Force.comp j k))
  have t := give (y:=y) (v:=v) (M:=M) b.facts.data
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  exact (((t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra _ (extra _ nv))).inlineProof (extra _ nM)).inlineProof ny

theorem compose (P : Push) (Q : Pull) (U : Update Γ y l M v w)
    (e : Pf Γ (link t y) 0) (nr : Pf Γ (number r) 512)
    (root : Pf Γ (DecoderArithmetic.Path.point r l M v) 128) (old : Pf Γ (step t l M v) 96) :
    Pf Γ (pairAt reach r y) (2^234+354) := by
  have h := U.push P nr root
  have g := advanceAll U P Q e old
  let ρ := two r y
  let τ : Fin 3 → Fin n := Fin.cases l ρ
  let σ : Fin 4 → Fin n := Fin.cases M τ
  have m : Build Γ (matrix r y l M w) Strong.K (2^234+246) :=
    (done U.common).and ((done h).and ((done U.insert).and (done g)))
  unfold matrix step different bad at m
  rw [← numeralF,← numeralF] at m
  have u : Build Γ (pairAt reach r y) Strong.K (2^234+354) := by
    unfold pairAt reach
    refine choose (e:=2^234+318) ρ U.nl (choose (e:=2^234+282) τ U.scale.nM
      (choose (e:=2^234+246) σ U.scale.nw ?_))
    exact m
  exact u (fit ((reachSize r y).trans (by decide)))

structure Start (Γ : List (HF.Formula n)) (r t y : Fin n) : Prop where
  base : Base Γ
  nr : Pf Γ (number r) 512
  nt : Pf Γ (number t) 512
  ny : Pf Γ (number y) 512
  earlier : Pf Γ (.mem y t) 48
  edge : Pf Γ (link t y) 0

theorem Start.map (A : Start Γ r t y) (i : Force.extend f Γ Δ) :
    Start Δ (f r) (f t) (f y) := by
  have e := carry i A.edge
  rw [linkMap] at e
  exact ⟨A.base.map i,num i A.nr,num i A.nt,num i A.ny,carry i A.earlier,e⟩

theorem changeRow (G : Growth) (P : Push) (Q : Pull) (A : Start Γ r t y)
    (nl : Pf Γ (number l) 512) (nM : Pf Γ (number M) 512) (nv : Pf Γ (number v) 512)
    (h : Pf Γ (matrix r t l M v) 24) :
    Pf Γ (pairAt reach r y) (2^236) := by
  have k := matrixSize r t l M v
  have a := fit (k.trans (by decide : 2000 ≤ 4000))
  rw [matrix,depth_and,depth_and,depth_and] at k
  have b : price (andF (DecoderArithmetic.Path.point r l M v) (andF (DecoderArithmetic.Path.point t l M v) (step t l M v))) ≤ Strong.K := by
    apply fit
    rw [depth_and,depth_and]; omega
  have c : price (andF (DecoderArithmetic.Path.point t l M v) (step t l M v)) ≤ Strong.K := by
    apply fit
    rw [depth_and]; omega
  have next := (h.right a).right b
  have low := G A.base A.ny A.nt nl A.earlier
    (pad ((next.left c).left (pointCost t l M v)) (by decide))
  let p := andF (number 0) (DecoderArithmetic.Path.product v.succ y.succ M.succ 0)
  have i := bind Γ p
  have h₀ : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have z := resultSize v y M
  have small : price p ≤ Strong.K := by
    change depth (ex p) ≤ 2200 at z
    rw [depth_ex] at z
    exact fit (by omega)
  have A' := A.map i
  have s : Scale (p :: Γ.map (rename Fin.succ)) y.succ M.succ v.succ 0 :=
    ⟨A'.base,A'.ny,num i nM,num i nv,pad (h₀.left small) (by decide),pad (h₀.right small) (by decide)⟩
  have m := carry i (h.left a)
  have g := carry i (next.right c)
  rw [DecoderArithmetic.Path.multipleMap] at m
  rw [stepMap] at g
  let q := DecoderArithmetic.Path.bound y.succ l.succ
  have j := Force.addContext (p :: Γ.map (rename Fin.succ)) q
  have U : Update (q :: p :: Γ.map (rename Fin.succ)) y.succ l.succ M.succ v.succ 0 :=
    ⟨s.map j,extra q (num i nl),extra q m,get List.mem_cons_self⟩
  have ret := compose P Q U (extra q A'.edge) (extra q A'.nr)
    (pad (extra q (marked i ((h.right a).left b))) (by decide)) (extra q g)
  have d := carry i low
  rw [DecoderArithmetic.Path.boundMap] at d
  have f := dividend A.base A.ny nM nv
  refine pad (f.exE (p:=p) (q:=pairAt reach r y) (e:=2^234+(2^234+354)) ?_
    (room (z.trans (by decide))) (room ((reachSize r y).trans (by decide)))) ?_
  · rw [Children.renamePairAt]
    exact ret.inlineProof d
  · decide

abbrev addNum (Γ : List (HF.Formula n)) (u : HF.Formula (n+1)) :=
  andF (number 0) u :: Γ.map (rename Fin.succ)

theorem openNum {u : HF.Formula (n+1)} (a : Pf Γ (DecoderArithmetic.Path.guard u) d)
    (small : depth (DecoderArithmetic.Path.guard u) ≤ 4000)
    (k : Force.extend Fin.succ Γ (addNum Γ u) → Pf (addNum Γ u) (number 0) 512 →
         Pf (addNum Γ u) u 24 → Pf (addNum Γ u) (pairAt reach r.succ y.succ) e) :
    Pf Γ (pairAt reach r y) (max d e + 48) := by
  let p := andF (number 0) u
  have s : price p ≤ Strong.K := by
    change depth (ex p) ≤ 4000 at small
    rw [depth_ex] at small
    exact fit (by omega)
  have h : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  refine a.exE (p:=p) (q:=pairAt reach r y) ?_ (room small)
    (room ((reachSize r y).trans (by decide)))
  rw [Children.renamePairAt]
  exact k (bind Γ p) (pad (h.left s) (by decide)) (h.right s)

theorem extendAt (G : Growth) (P : Push) (Q : Pull) (A : Start Γ r t y)
    (h : Pf Γ (pairAt reach r t) 0) : Pf Γ (pairAt reach r y) (2^240) := by
  rw [exactReach] at h
  have c := DecoderArithmetic.Path.guarded (matrixSize r.succ.succ.succ t.succ.succ.succ 2 1 0) (by decide)
  have b := DecoderArithmetic.Path.guarded c (by decide)
  have a := DecoderArithmetic.Path.guarded b (by decide)
  refine pad (openNum (r:=r) (y:=y) (e:=2^236+96) h (a.trans (by decide)) ?_) (by decide)
  intro i nl k
  refine openNum (r:=r.succ) (y:=y.succ) (e:=2^236+48) k (b.trans (by decide)) ?_
  intro j nM m
  refine openNum (r:=r.succ.succ) (y:=y.succ.succ) (e:=2^236) m (c.trans (by decide)) ?_
  intro s nv z
  exact changeRow G P Q (A.map (Force.comp i (Force.comp j s)))
    (num (Force.comp j s) nl) (num s nM) nv z

private theorem rootNumber : Pf base (number 7) 512 := by
  have E := arithmetic.1.data.basis.env.toEqEnv
  have e : Pf base (.eq 7 16) 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have nt : Pf base (number 16) 0 := get (.tail _ List.mem_cons_self)
  have g : Order.AtRank.Agree Strong.K base (fun _ : Fin 1 => 16) (fun _ => 7) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have k := Order.AtRank.congr E (number 0) (by decide +kernel) _ _ g (by decide)
  exact pad (ap k nt) (by decide +kernel)

theorem extend (G : Growth) (P : Push) (Q : Pull) : Extend := by
  intro y hy
  have i := into base 4
  have j := Force.comp (Force.addContext one (HF.Formula.mem y 13))
    (Force.addContext (HF.Formula.mem y 13 :: one) (link 13 y))
  have k := Force.comp i j
  have h : Pf base (pairAt reach 7 11) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have nt : Pf base (number 11) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have b : Base base := ⟨arithmetic.1,fun _ hu => closedIn hu⟩
  have ny : Pf one (number y) 512 := by
    rcases hy with rfl | rfl
    · exact pad (parts base 4).1 (by decide)
    · exact pad (parts base 4).2.1 (by decide)
  have w := carry k h
  rw [Children.renamePairAt] at w
  exact extendAt (r:=9) (t:=13) (y:=y) G P Q
    ⟨b.map k,num k rootNumber,num k nt,num j ny,get (.tail _ List.mem_cons_self),
      get List.mem_cons_self⟩ w
end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach

end

