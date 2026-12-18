import Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderPoint
import Q5Bounds.Q5.Lower.Frontend.CodePermutationMemberRank
import Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

/-! # A cut moves with its ambient condition

Suppose F maps p to q and a to c, where a cuts p at t. For a
member of c, go back to its match in a. This is a member of p in
Vt, so the original member Order.Compose.belongs to q by functionality of matches,
and to Vt by rank preservation. Conversely a member of q in Vt
matches a member of p. The reverse match puts that member in Vt,
so it Order.Compose.belongs to a. Matching forward through F(a,c) puts the
original member in c.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

open GraphKit.Orders (inLevelF cutF dep_in dep_cut)
open Order.Compose (renBelongs)
open Decide.CheckRank (Frame)
variable {p q v w z : Fin n}

structure MatchData (Γ : List (HF.Formula n)) (F S b M t : Fin n) : Prop where
  high : Frame Γ b M
  ext : Ext Γ
  small : Pf Γ (.mem t b) 24
  pairs : Order.pairLaw n ∈ Γ
  sw : Swaps Γ S
  below : Total.Below Γ F t
  func : Pf Γ (functional F) 0
  back : Pf Γ (Reverse.symmetric F) 0
  law : Pf Γ (graph .condition F M S) 0

theorem MatchData.map (k : MatchData Γ F S b M t) (i : Force.extend f Γ Δ) :
    MatchData Δ (f F) (f S) (f b) (f M) (f t) :=
  ⟨k.high.map i,k.ext.map i,carry i k.small,Decide.Graph.carryPair i k.pairs,
    k.sw.map i,Total.Below.map k.below i,carry i k.func,carry i k.back,carryGraph i k.law⟩

namespace MatchData

private theorem imageMem (k : MatchData Γ F S b M t) (h : Pf Γ (entry F p q) 512)
    (m : Pf Γ (.mem w p) 512) (l : Pf Γ (member .condition F S w v) 24) :
    Pf Γ (.mem v q) (2^211) := by
  have z := forward (readCovers k.sw.eq k.law h) m
  have size : depth (andF (.mem 0 q.succ) (member .condition F.succ S.succ w.succ 0)) ≤ 430 := by
    have a := depMember .condition F.succ S.succ w.succ 0
    simp only [depth_and,depth]
    omega
  refine pad (openAt (Q:=.mem v q) (e:=2^210+20) z (size.trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i row
  have a := k.map i
  have r := Hit.mk row size
  have eql := same a.sw.eq a.ext a.sw a.func r.right.pf (z:=v.succ) (carry i l)
  exact pad (ap (a.sw.eq.mem eql (a.sw.eq.refl q.succ)) r.left.pf) (by decide)

private theorem bySource (k : MatchData Γ F S b M t) (h : Pf Γ (entry F p q) 512)
    (m : Pf Γ (.mem v q) 24) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w, Pf Δ (.mem w (f p)) 24 → Pf Δ (member .condition (f F) (f S) w (f v)) 24 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max 13275 d+48) := by
  have z := backward (readCovers k.sw.eq k.law h) (pad m (by decide))
  have size : depth (andF (.mem 0 p.succ) (member .condition F.succ S.succ 0 v.succ)) ≤ 430 := by
    have a := depMember .condition F.succ S.succ 0 v.succ
    simp only [depth_and,depth]
    omega
  refine openAt (Q:=Q) (e:=d) z (size.trans (by decide)) (sz.trans (by decide)) ?_
  intro Θ i row
  have r := Hit.mk row size
  exact body i 0 r.left.pf r.right.pf

private theorem bounds (k : MatchData Γ F S b M t)
    (h : Pf Γ (member .condition F S w v) 24) (l : Pf Γ (inLevelF w t) d) :
    Pf Γ (inLevelF v t) (max d (2^240)+3) := by
  refine cite (Q:=inLevelF v t) (e:=2^240) l ((dep_in ..).trans (by decide)) ((dep_in ..).trans (by decide)) ?_
  let A := inLevelF w t
  have z := k.map (plusHyp Γ A)
  exact memberRank z.high z.ext z.small z.pairs z.sw z.below z.func
    (get List.mem_cons_self) (extra A h)

private theorem prebound (k : MatchData Γ F S b M t)
    (h : Pf Γ (member .condition F S w v) 24) (l : Pf Γ (inLevelF v t) 24) :
    Pf Γ (inLevelF w t) (2^240+3) := by
  have a := reverse k.sw k.back h
  refine cite (Q:=inLevelF w t) (e:=2^240) a ((depMember ..).trans (by decide)) ((dep_in ..).trans (by decide)) ?_
  let A := member .condition F S v w
  have z := k.map (plusHyp Γ A)
  exact memberRank z.high z.ext z.small z.pairs z.sw z.below z.func
    (pad (extra A l) (by decide)) (get List.mem_cons_self)

private theorem belongsSize (v q t : Fin n) : depth (Order.Compose.belongs v q t) ≤ 430 := by
  have h := dep_in v t
  simp only [Order.Compose.belongs,depth_and,depth]
  omega

private theorem cutLeft (k : MatchData Γ F S b M t)
    (pq : Pf Γ (entry F p q) 512) (ac : Pf Γ (entry F a u) 512)
    (l : Hit Γ (cutF p t a) 24) (m : Pf Γ (.mem v u) 0) :
    Pf Γ (Order.Compose.belongs v q t) (2^240+75) := by
  refine k.bySource (Q:=Order.Compose.belongs v q t) (d:=2^240+27) ac (pad m (by decide)) (belongsSize ..) ?_
  intro i Δ f j w mem rel
  rw [renBelongs]
  have z := k.map j
  have e := (l.shiftCut j).was mem
  have r := z.imageMem (p:=f p) (q:=f q) (carry j pq) (pad e.left.pf (by decide)) rel
  have s := z.bounds rel e.right.pf
  exact (done r).leftRight (done s) (belongsSize ..)

private theorem cutRight (k : MatchData Γ F S b M t)
    (pq : Pf Γ (entry F p q) 512) (ac : Pf Γ (entry F a u) 512)
    (l : Hit Γ (cutF p t a) 24) (m : Pf Γ (Order.Compose.belongs v q t) 0) :
    Pf Γ (.mem v u) (2^240+79) := by
  have h := Hit.mk m (belongsSize ..)
  refine k.bySource (Q:=.mem v u) (d:=2^240+31) pq h.left.pf (of_decide_eq_true rfl) ?_
  intro i Δ f j w mem rel
  have z := k.map j
  have s := z.prebound rel (Order.Compose.Rank.carryIn j h.right.pf)
  have old := (l.shiftCut j).put (pad mem (show 24 ≤ 2^240+3 by decide)) s
  let A := HF.Formula.mem w (f a)
  have c := plusHyp Δ A
  refine cite (Q:=.mem (f v) (f u)) (e:=2^211) old (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  exact (z.map c).imageMem (p:=f a) (q:=f u) (w:=w) (v:=f v) (carry (comp j c) ac)
    (get List.mem_cons_self) (extra A rel)

theorem cut (k : MatchData Γ F S b M t)
    (pq : Pf Γ (entry F p q) 512) (ac : Pf Γ (entry F a u) 512)
    (src : Pf Γ (cutF p t a) 24) : Pf Γ (cutF q t u) (2^240+109) := by
  have l := Hit.mk src ((dep_cut ..).trans (by decide))
  let A := HF.Formula.mem 0 u.succ
  let B := Order.Compose.belongs 0 q.succ t.succ
  have i := Order.added A Γ
  have j := Order.added B Γ
  have left := (k.map i).cutLeft (p:=p.succ) (q:=q.succ) (a:=a.succ) (u:=u.succ)
    (carry i pq) (carry i ac) (l.shiftCut i) (v:=0) (get List.mem_cons_self)
  have right := (k.map j).cutRight (p:=p.succ) (q:=q.succ) (a:=a.succ) (u:=u.succ)
    (carry j pq) (carry j ac) (l.shiftCut j) (v:=0) (get List.mem_cons_self)
  exact ((done left).imp.leftRight (done right).imp).all ((dep_cut ..).trans (by decide))

end MatchData

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end

/-! # Pulling back one test through the same history

Open the given cut a' and the triple at t. The two endpoints of
that triple are already in Vt by the definition of the history.
Choose their two images using totality strictly below b. The image
of a' cuts the original condition by symmetry and the cut lemma.
The induction hypothesis moves the triple at t. Retain the inverse
condition as a witness common to every index and value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done test depthTest renTest renCons renFire small up)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

open GraphKit.Orders (inLevelF cutF dep_in dep_cut)
open Order.Compose (rows equation renRows renEquation renTriple renCut unpack)
open Decide.Graph (entryEq)

theorem rowAt (h : Pf Γ (Order.history g b) 24) (m : Pf Γ (.mem t b) 0)
    (x y : Fin n) : Hit Γ (Order.Compose.equation g t x y) 31 := by
  have z : Hit Γ (.all (.imp (.mem 0 b.succ) (Order.Compose.rows g.succ 0))) 24 :=
    ⟨h,(Order.Compose.histDepth g b).trans (by decide)⟩
  have w := z.atSlot t
  rw [rename,renRows] at w
  have q := (w.ap m).atSlot x
  rw [rename,renEquation] at q
  have l := q.atSlot y
  rw [renEquation] at l
  exact l

private theorem pairPull (k : MatchData Γ F S b M t) (ih : Earlier Γ F g t)
    (pq : Pf Γ (entry F x x') 0) (src : Pf Γ (cutF x' t a') 24)
    (rh : Pf Γ (entry F r' r) 24) (ah : Pf Γ (entry F a' a) 24)
    (firing : Pf Γ (tripleF g t r' a') 24) :
    Pf Γ (pullTest g F x t r') (26*T+72) := by
  have l := k.cut (backEntry k.back pq) (pad ah (by decide)) src
  have z := ih (selfExtension Γ) r' r a' a (pad rh (by decide)) (pad ah (by decide)) firing
  have v : Goal Γ (test g x t r) (26*T+36) := by
    unfold test
    refine Goal.witness a (d:=26*T+24) ?_
    rw [Line.rename_and,renCut,renTriple]
    exact (done l).leftRight (done z)
  have q : Goal Γ (pullTest g F x t r') (26*T+72) := by
    unfold pullTest
    refine Goal.witness r (d:=26*T+60) ?_
    rw [Line.rename_and,entryEq,renTest]
    exact (done rh).leftRight v
  exact q ((pullSize ..).trans (by decide))

variable {α : Fin n}

private theorem endpoints (k : MatchData Γ F S b M t) (all : Total.Below Γ F b)
    (ih : Earlier Γ F g t) (hist : Pf Γ (Order.history g α) 24)
    (m : Pf Γ (.mem t α) 0) (pq : Pf Γ (entry F x x') 0)
    (src : Pf Γ (cutF x' t a') 24) (firing : Pf Γ (tripleF g t r' a') 24) :
    Pf Γ (pullTest g F x t r') (26*T+168) := by
  have steps := unpack (((rowAt hist m r' a').left.ap firing).pf)
  have rv := all (selfExtension Γ) t r' (pad k.small (by decide)) (pad steps.left.pf (by decide))
  have av := all (selfExtension Γ) t a' (pad k.small (by decide)) (pad steps.right.left.pf (by decide))
  refine Total.byValue (Q:=pullTest g F x t r') (d:=26*T+120) rv
    ((pullSize ..).trans (by decide)) ?_
  intro k' Λ f i r _ rh
  rw [renPull]
  have h := carry i av
  rw [Total.renValue] at h
  refine Total.byValue (Q:=pullTest (f g) (f F) (f x) (f t) (f r')) (d:=26*T+72) h
    ((pullSize ..).trans (by decide)) ?_
  intro k'' Ξ σ j a _ ah
  rw [renPull]
  have z := comp i j
  have l := carry z src
  rw [renCut] at l
  exact pairPull (k.map z) (Earlier.map ih z) (x:=σ (f x)) (x':=σ (f x'))
    (r:=σ r) (r':=σ (f r')) (carry z pq) l (carry j rh) ah (carry z firing)

theorem pull (k : MatchData Γ F S b M t) (all : Total.Below Γ F b)
    (ih : Earlier Γ F g t) (hist : Pf Γ (Order.history g α) 24)
    (m : Pf Γ (.mem t α) 0) (pq : Pf Γ (entry F x x') 0)
    (r0 : Pf Γ (test g x' t r') 0) : Pf Γ (pullTest g F x t r') (28*T) := by
  let A := andF (cutF x'.succ t.succ 0) (tripleF g.succ t.succ r'.succ 0)
  have i := Order.added A Γ
  have z : Hit Γ (ex A) 0 := ⟨r0,(depthTest ..).trans (by decide)⟩
  have h := carry i hist
  rw [Order.renameHistory] at h
  refine pad (z.elim (p:=pullTest g F x t r') (e:=26*T+168)
    ?_ ((pullSize ..).trans (by decide))) (by decide)
  rw [renPull]
  exact done (endpoints (k.map i) (Total.Below.map all i) (Earlier.map ih i)
    h (carry i m) (x:=x.succ) (x':=x'.succ) (r':=r'.succ) (a':=0)
    (carry i pq) z.opened.left.pf z.opened.right.pf)

/-- The complete consistency field at one earlier coordinate. -/
theorem consistentBelow (h : Decide.CheckRank.Frame Γ b M) (ext : Ext Γ)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (back : Pf Γ (Reverse.symmetric F) 0)
    (law : Pf Γ (graph .condition F M S) 0) (all : Pf Γ (Total.allLevels F b) 0)
    (ih : Earlier Γ F g t) (orig : Pf Γ (Order.record g α x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t α) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (test g x' t r') 0) (i : Pf Γ (.mem t b) 24) :
    Pf Γ (consistentF g x' y' t r') (30*T) := by
  let P := Total.previous F b b
  have j := plusHyp Γ P
  have p : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have prev : Total.Below (P :: Γ) F t := Total.usePrev (G:=F) (α:=b) p (h.map j).layer (h.map j) (extra P i) (extra P i)
  have z : MatchData (P :: Γ) F S b M t :=
    ⟨h.map j,ext.map j,extra P i,.tail _ pairs,s.map j,prev,extra P func,
      extra P back,extra P law⟩
  have out := pull z (Total.useAll (extra P all)) (Earlier.map ih j)
    (extra P (orderRecord orig).left.pf) (extra P m) (extra P l) (extra P r0)
  have v := consistent (r':=r') s back law ih orig l k m ct
  have u := pad (cite (Q:=pullTest g F x t r') (e:=28*T)
    (Total.topPrior all) ((Total.prevSize ..).trans (by decide))
    ((pullSize ..).trans (by decide)) out) (show 28*T+3 ≤ 29*T by decide)
  exact v u

theorem consistentAt (h : Decide.CheckRank.Frame Γ b M) (ext : Ext Γ)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (back : Pf Γ (Reverse.symmetric F) 0)
    (law : Pf Γ (graph .condition F M S) 0) (all : Pf Γ (Total.allLevels F b) 0)
    (ih : Earlier Γ F g t) (orig : Pf Γ (Order.record g b x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (test g x' t r') 0) : Pf Γ (consistentF g x' y' t r') (30*T) :=
  consistentBelow h ext pairs s func back law all ih orig l k m ct r0 (pad m (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
