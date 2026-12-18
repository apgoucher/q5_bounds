import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailLaws
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushCut
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignShift

/-! # Extending the object assignment and its numerical stack together

At the head use the singleton table for the new variable. At a successor
index the old row provides both a term lookup and an answer. Shift each
past its own head, keeping the value of the variable unchanged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open GraphKit (depth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {i j k t x y z o a r u σ τ N N' A H S : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
namespace RealHead

/-- The arithmetic index from the old assignment can have a different
name from the object index. Addition by zero identifies them. -/
private theorem sameStep (B : Base Γ) (nk : Pf Γ (number k) 0)
    (zero : Pf Γ (numeralF z 0) 0) (step : Pf Γ (successor k t) 0)
    (sum : Pf Γ (plus k z j) 72) : Pf Γ (successor j t) 24000 := by
  rw [numeralF] at zero
  let P := plus k z j
  have F := (B.map (Force.addContext Γ P)).facts
  have l := DecoderArithmetic.Unpair.sumZero F.data.basis.env
    (extra P nk).arithmetic (extra P zero).arithmetic
  have eq := DecoderArithmetic.Unpair.LeftProof.sameAdd (v:=j) F.data F.compare
    (AddSeed.pad l (by decide)) (AddSeed.get List.mem_cons_self)
  let E := HF.Formula.eq k j
  have h := DecoderArithmetic.Unpair.shiftSucc (x:=k) (y:=j) (F.data.basis.env.push E)
    (AddSeed.get List.mem_cons_self) (extra E (extra P step)).arithmetic
  exact pad (((h.inlineProof eq).enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof sum)
    (by decide)

/-- After extending both stacks, the same new tag serves the lookup
and the answer. The new displacement is again zero. -/
private theorem oldAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (zero : Pf Γ (numeralF z 0) 0)
    (nk : Pf Γ (number k) 0) (nt : Pf Γ (number t) 0)
    (step : Pf Γ (successor k t) 0) (nu : Pf Γ (number u) 24)
    (val : Pf Γ (variableValue (s 2) (s 4) σ k u) 3200)
    (tag : Pf Γ (tagged 0 x t) 0)
    (ans : Pf Γ (CanHit (combined Rest.rest) 0 x r u) (2^237+1000)) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+1220) := by
  let P := variableValue (s 2) (s 4) σ k u
  have h := olderValue (u:=u) (B.map (Force.addContext Γ P)) add (extra P live)
    (extra P ord) (extra P fresh) (extra P nk) (extra P step) (extra P tag)
    (get List.mem_cons_self)
  rw [numeralF] at zero
  have q := DecoderArithmetic.Unpair.sumZero B.ground.env nt.arithmetic zero.arithmetic
  exact assignedAtIntro (d:=2^237+1000) (combinedSize (Rest.small.trans (by decide)))
    (pad nu (by decide)) (pad nt (by decide)) (q.enlarge (by decide) (by decide))
    (pad tag (by decide)) (pad (h.inlineProof val) (by decide)) (pad tag (by decide)) ans

private theorem headAt (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (arg : Pf Γ (.mem i (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0)
    (ni : Pf Γ (number i) 0) (na : Pf Γ (number a) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (pair : Pf Γ (pairF i a r) 0)
    (emptyT : Pf Γ (empty t) 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^232+221) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have h := BindingLaw.atZero (Initial.forBook B.toBook) sg B.toBook (B.laws _ add)
    nz zero.arithmetic ni na.arithmetic nr.arithmetic pair.arithmetic arg ord fresh
  rw [numeralF] at zero
  have e := B.ground.env.emptyEq emptyT.arithmetic zero.arithmetic
  exact assignedAtChange sg B.basis (e.enlarge (by decide) (by decide)) h

private theorem mapOrd {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) (h : Pf Γ (ordered i σ τ) 0) :
    Pf Δ (ordered (f i) (f σ) (f τ)) 0 := by
  have p := carry e h
  rw [Order.renameOrdered] at p
  exact p

private theorem mapStep {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) (h : Pf Γ (successor k t) 0) :
    Pf Δ (successor (f k) (f t)) 0 := carry e h

private theorem mapLive {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) (h : Pf Γ (.mem x y) 0) :
    Pf Δ (.mem (f x) (f y)) 0 := carry e h

private theorem mappedAt {m d : Nat} {Δ : List (HF.Formula m)} {T : Fin n}
    {good : HF.Formula 1} {f : Fin n → Fin m}
    (h : Pf Δ (assignedAt good (f T) (f τ) (f z) (f r) (f t)) d) :
    Pf Δ (rename f (assignedAt good T τ z r t)) d := by
  rw [assignedAtMap]
  exact h

attribute [local irreducible] CanHit assignedAt variableValue

private theorem linkAt (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (pair : Pf Γ (pairF i a r) 0) (nk : Pf Γ (number k) 0)
    (step : Pf Γ (successor k t) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) σ k u) 3200)
    (nu : Pf Γ (number u) 24) (nj : Pf Γ (number j) 0) (nt : Pf Γ (number t) 0)
    (inc : Pf Γ (successor j t) 0) (ty : Pf Γ (tagged 0 y j) 144)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 y a u) 144) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+22000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (withTailAnswer (d:=2^237+1220)
    (Q:=assignedAt (combined Rest.rest) (s 4) τ z r t)
    B reg add one nj nt inc pair nr nu ty hit
    ((assignedAtSize sg (s 4) τ z r t).trans (by decide)) ?_) (by decide)
  intro m Θ f g l tag ans
  have p := mapOrd g ord
  have h := carry g val
  rw [valueMap] at h
  have b := B.map g
  have vi := mapLive g live
  have vf := mapLive g fresh
  have n₀ := Row.MP.numMap g nk
  have n₁ := Row.MP.numMap g nt
  have n₂ := Row.MP.numMap g nu
  have zz := mapLit g zero
  have st := mapStep g step
  have out := oldAt (i:=f i) (k:=f k) (t:=f t) (u:=f u) (x:=l) (r:=f r)
    b add vi p vf zz n₀ n₁ st n₂ h tag ans
  exact mappedAt (f:=f) (T:=s 4) out

private theorem linkTail (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (pair : Pf Γ (pairF i a r) 0) (nk : Pf Γ (number k) 0)
    (step : Pf Γ (successor k t) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) σ k u) 3200)
    (nu : Pf Γ (number u) 24) (nj : Pf Γ (number j) 48)
    (sum : Pf Γ (plus k z j) 72) (ty : Pf Γ (tagged 0 y j) 144)
    (hit : Pf Γ (CanHit (combined Rest.rest) 0 y a u) 144) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+50000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have st := sameStep B.basis nk zero step sum
  have nt := AddAdvance.isSuccNumber B.ground.env nk.arithmetic step.arithmetic
  let P := number j
  let L := number t
  let M := successor j t
  let Δ := M::L::P::Γ
  have e : Force.extend id Γ Δ := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext _ L) (Force.addContext _ M))
  suffices h : Pf Δ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+22000) by
    have l := h.inlineProof (extra L (extra P st))
    have m := l.inlineProof (extra P (nt.enlarge (show AddSeed.K ≤ K by decide) le_rfl))
    exact pad (m.inlineProof nj) (by decide)
  have nt' : Pf Δ (number t) 0 := get (.tail _ List.mem_cons_self)
  have nj' : Pf Δ (number j) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have st' : Pf Δ (successor j t) 0 := get List.mem_cons_self
  have lift {d} {Q : HF.Formula n} (h : Pf Γ Q d) : Pf Δ Q d :=
    extra M (extra L (extra P h))
  exact linkAt (B.map e) reg add (lift live) (lift ord) (lift fresh) (lift nr)
    (lift zero) (lift one) (lift pair) (lift nk) (lift step) (lift val) (lift nu)
    nj' nt' st' (lift ty) (lift hit)

private theorem tailAt (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (ord : Pf Γ (ordered i σ τ) 0)
    (fresh : Pf Γ (.mem τ (s 2)) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (pair : Pf Γ (pairF i a r) 0) (nk : Pf Γ (number k) 0)
    (step : Pf Γ (successor k t) 0)
    (row : Pf Γ (assignRow (combined Rest.rest) (s 4) σ z a k u x y j) 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+50000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have val := (sampleValue B.ground sg row).2.2.1
  have r₁ := Row.MP.parts row ((assignRowSize sg ..).trans (by decide))
  have r₂ := Row.MP.parts r₁.2.1 r₁.2.2.2
  have r₃ := Row.MP.parts r₂.2.1 r₂.2.2.2
  have r₄ := Row.MP.parts r₃.2.1 r₃.2.2.2
  have r₅ := Row.MP.parts r₄.2.1 r₄.2.2.2
  have r₆ := Row.MP.parts r₅.2.1 r₅.2.2.2
  exact linkTail B reg add live ord fresh nr zero one pair nk step val
    r₁.1 r₂.1 r₃.1 r₆.1 r₆.2.1

private theorem sampleAt (site : GrammarSite Γ G s Λ A H S)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (nk : Pf Γ (number k) 0) (inc : Pf Γ (successor k t) 0) (pair : Pf Γ (pairF i a r) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (lt : Pf Γ (.mem k N) 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+50400) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  refine sample (d:=2^237+50000) (Q:=assignedAt (combined Rest.rest) (s 4) τ z r t)
    sg asn lt ((assignedAtSize sg (s 4) τ z r t).trans (by decide)) ?_
  intro m Θ g e u x y j row
  have p := mapOrd e ord
  have b := site.book.map e
  have vi := mapLive e live
  have vf := mapLive e fresh
  have n₀ := Row.MP.numMap e nk
  have n₁ := Row.MP.numMap e nr
  have zz := mapLit e zero
  have oo := mapLit e one
  have pr := mapPair e pair
  have st := mapStep e inc
  have h := tailAt (i:=g i) (k:=g k) (t:=g t) (u:=u) (x:=x) (y:=y) (j:=j)
    b site.reg site.add vi p vf n₁ zz oo pr n₀ st row
  exact mappedAt (f:=g) (T:=s 4) h

theorem atIndex (site : GrammarSite Γ G s Λ A H S)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (ni : Pf Γ (number i) 0) (na : Pf Γ (number a) 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (step : Pf Γ (successor N N') 0) (pair : Pf Γ (pairF i a r) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (lt : Pf Γ (.mem t N') 0) :
    Pf Γ (assignedAt (combined Rest.rest) (s 4) τ z r t) (2^237+2^223) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have h := headAt (t:=t) (site.book.map (Force.addContext Γ (empty t))) site.add
    (extra _ arg) (extra _ ord) (extra _ fresh) (extra _ nz) (extra _ ni) (extra _ na)
    (extra _ nr) (extra _ zero) (extra _ pair) (get List.mem_cons_self)
  refine pad (Row.Unary.Alignment.belowCases (d:=2^237+50400)
    (P:=assignedAt (combined Rest.rest) (s 4) τ z r t) site.book.basis
    site.book.ground (pad nN (by decide)) step lt ((assignedAtSize sg ..).trans (by decide))
    (pad h (by decide)) ?_) (by decide)
  intro Δ f nk inc below
  have old := carry f asn
  rw [assignedMap] at old
  have p := mapOrd f ord
  have vi := mapLive f live
  have vf := mapLive f fresh
  have n₁ := Row.MP.numMap f nr
  have zz := mapLit f zero
  have oo := mapLit f one
  have pr := mapPair f pair
  have w := sampleAt (i:=i.succ) (k:=0) (t:=t.succ) (N:=N.succ)
    (site.map f) vi p vf n₁ zz oo nk inc pr old below
  exact mappedAt (f:=Fin.succ) (T:=s 4) w

end RealHead

theorem realHead (site : GrammarSite Γ G s Λ A H S)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (ni : Pf Γ (number i) 0) (na : Pf Γ (number a) 0)
    (_nN' : Pf Γ (number N') 0) (nr : Pf Γ (number r) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF o 1) 0)
    (sum : Pf Γ (plus N o N') 0) (pair : Pf Γ (pairF i a r) 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0) :
    Pf Γ (Assigned (combined Rest.rest) (s 4) τ N' z r) (2^238) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have st := Row.Rejection.Probe.Calc.readSucc site.book.basis sum (pad one (by decide))
  let P := HF.Formula.mem 0 N'.succ
  let L := successor N.succ N'.succ
  let b := Strong.bind Γ P
  let e := Force.comp b (Force.addContext _ L)
  have p := carry e ord
  rw [Order.renameOrdered] at p
  have q := carry e asn
  rw [assignedMap] at q
  have h := RealHead.atIndex (t:=0) (N':=N'.succ) (site.map e)
    (carry e live) (carry e arg) p (carry e fresh) (Row.MP.numMap e nN)
    (Row.MP.numMap e nz) (Row.MP.numMap e ni) (Row.MP.numMap e na) (Row.MP.numMap e nr)
    (mapLit e zero) (mapLit e one) (get List.mem_cons_self) (mapPair e pair) q
    (get (.tail _ List.mem_cons_self))
  have value := h.inlineProof (carry b st)
  have out : Fits Γ (Assigned (combined Rest.rest) (s 4) τ N' z r) (2^238) :=
    (done value).imp.all.pad (by decide)
  exact out ((assignedSize sg ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
