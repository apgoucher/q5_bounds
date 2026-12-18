import Q5Bounds.Q5.Lower.Frontend.CodeRowTermEquation
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCommon
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise

/-! # The child of a coded unary term is present and unique -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open private Source.Forcing.Arithmetic.Test.Terms.nextF
  from Q5Bounds.Q5.Lower.Frontend.TermRead
open private smallerTagged from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderNine
open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
open MP.Tag (mapPair mapTag openTag cancel)
open MP.Tag.Shell (injective)
open Trail (Fits done)

private theorem lessTag (A : Base Γ) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) : Pf Γ (.mem r a) (2^225) := by
  refine pad (openTag (p:=.mem r a) (e:=2^224+600) (by decide) tag (of_decide_eq_true rfl) ?_)
    (by decide)
  intro m Δ f h i num pair
  let N := number (f r)
  let P := pairF i (f r) (f a)
  let Q := numeralF i 2
  let e := Force.comp (Force.addContext Δ N) (Force.comp (Force.addContext (N::Δ) P)
    (Force.addContext (P::N::Δ) Q))
  have k := smallerTagged (t:=i) (y:=f r) (a:=f a) (j:=1) (by decide) ((A.map h).map e)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ List.mem_cons_self))
  have p := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((p.inlineProof (extra P (extra N num))).inlineProof
    (extra N pair)).inlineProof (MP.numMap h nr)) (by decide)

private theorem lessChild (A : Base Γ) (na : Pf Γ (number a) 512) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) (zero : Pf Γ (empty z) 0) (eq : Pf Γ (pairF b z r) 0) :
    Pf Γ (.mem b a) (2^226) := by
  let N := number a
  let M := number r
  let P := HF.Formula.mem r a
  let e := Force.comp (Force.addContext Γ N) (Force.comp (Force.addContext (N::Γ) M)
    (Force.addContext (M::N::Γ) P))
  have B := (A.map e).facts
  have nz := DecoderArithmetic.Commutative.emptyNumber B.data.basis.env (carry e zero).arithmetic
  have q := (DecoderArithmetic.Commutative.pair B (AddSeed.pad nz (by decide))
    (mapPair e eq).arithmetic).1
  have l := MP.Strict.weakStrict (z:=a) B (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) q (AddSeed.get (d:=0) List.mem_cons_self)
  have p := l.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((p.inlineProof (extra M (extra N (lessTag A nr tag)))).inlineProof
    (extra N nr)).inlineProof na) (by decide)

private def appRows (a b : Fin n) :=
  ex (ex (andF (empty 1) (andF (pairF b.succ.succ 1 0) (tagged 2 a.succ.succ 0))))

private theorem childSyntax (a b : Fin n) :
    rename (two a b) child = andF (.mem b a) (andF (number b) (appRows a b)) := by
  simp only [DecoderLookup.child,Source.Forcing.Arithmetic.Test.Terms.nextF,Line.rename_and,Line.rename_ex,
    Line.rename_number,Line.rename_pair,tagged,Line.rename_num,rename]
  rfl

theorem appChild (A : Base Γ)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) (zero : Pf Γ (empty z) 0) (eq : Pf Γ (pairF b z r) 0) :
    Pf Γ (hasChild a) (2^227) := by
  have s : depth (hasChild a) ≤ 200 := by rw [hasChild,depth_ex,depth_rename,childDepth]; decide
  have vars : Fits Γ (appRows a b) 72 := by
    apply Fits.some z
    rw [Line.rename_ex]
    apply Fits.some r
    rw [Line.rename_comp,Line.rename_and,Line.rename_and,Line.rename_pair]
    simp only [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done zero).and ((done eq).and (done tag))
  have out := (done (lessChild A na nr tag zero eq)).and ((done nb).and vars)
  have h : Fits Γ (hasChild a) (2^226+36) := by
    unfold hasChild
    apply Fits.some b
    rw [Line.rename_comp,SetArithmetic.two_map,childSyntax]
    exact out
  exact pad (h (s.trans (by decide))) (by decide)

private theorem cancelApp (C : MP.Context Γ U)
    (left : Pf Γ (tagged 2 a s) 48) (right : Pf Γ (tagged 2 a r) 0)
    (l : Pf Γ (pairF u v s) 48) (h : Pf Γ (pairF b z r) 0) :
    Pf Γ (.eq u b) (2^225) := by
  refine pad (openTag (p:=.eq u b) (e:=2^224+3000) (by decide) left (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e _ _ p
  refine pad (openTag (p:=.eq (f u) (f b)) (e:=2^224+2100) (by decide) (mapTag e right)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g i _ _ q
  have B := C.map (Force.comp e i)
  have a := (cancel injective B (mapPair i p) q).2
  let R := pairF (g (f u)) (g (f v)) (g (f s))
  have p' := MP.Tag.changeOutput (x:=g (f u)) (y:=g (f v)) (B.map (Force.addContext Δ' R)) (extra R a) (get List.mem_cons_self)
  have ll := mapPair (Force.comp e i) l
  have moved := p'.inlineProof ll
  have hh := mapPair (Force.comp e i) h
  exact pad (cancel injective B moved hh).1 (by decide)

theorem childUnique (C : MP.Context Γ U)
    (tag : Pf Γ (tagged 2 a r) 0) (eq : Pf Γ (pairF b z r) 0)
    (h : Pf Γ (rename (two a u) child) 24) : Pf Γ (.eq u b) (2^226) := by
  let P := andF (empty (1 : Fin (n+2))) (andF (pairF u.succ.succ 1 0) (tagged 2 a.succ.succ 0))
  rw [childSyntax] at h
  change Pf Γ (andF (.mem u a) (andF (number u) (ex (ex P)))) 24 at h
  have dP : depth P ≤ 900 := by
    have := MP.Tag.tagSize (k:=2) (by decide) a.succ.succ 0
    simp only [P,depth_and,MP.Tag.size,show depth (empty (1 : Fin (n+2))) = 2 by rfl]
    omega
  have t := h.right (fit (by
    simp only [depth_and,depth,DecoderLookup.numberDepth,depth_ex]; omega))
  have w := t.right (fit (by
    simp only [depth_and,DecoderLookup.numberDepth,depth_ex]; omega))
  let Ω := ex P :: Γ.map (rename Fin.succ)
  let Θ := P :: Ω.map (rename Fin.succ)
  have e := Force.comp (bind Γ (ex P)) (bind Ω P)
  have y : Pf Θ P 0 := get List.mem_cons_self
  have f := y.right (fit (dP.trans (by decide)))
  have k := Strong.fit (p:=andF (pairF u.succ.succ 1 0) (tagged 2 a.succ.succ 0))
    (by unfold P at dP; rw [depth_and] at dP; omega)
  have q₁ := mapTag e tag
  have q₂ := mapPair e eq
  have got := cancelApp (C.map e) (f.right k) q₁ (f.left k) q₂
  have v : Pf Ω (ex P) 0 := get List.mem_cons_self
  have q := v.exE (p:=P) (q:=.eq u.succ b.succ) got
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad (w.exE (p:=ex P) (q:=.eq u b) q
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

private def recursionAt (U σ a x : Fin n) : HF.Formula (n+1) :=
  andF (rename (two a.succ 0) child) (original.satF U.succ σ.succ 0 x.succ)

private theorem sizeAt (U σ a x : Fin n) : depth (recursionAt U σ a x) ≤ 500 := by
  simp only [recursionAt,depth_and,depth_rename,childDepth,originalDepth]
  decide

private theorem descend (val : Pf Γ (originalView U σ a x) (2^229+25))
    (yes : Pf Γ (hasChild a) (2^227)) :
    Pf Γ (ex (recursionAt U σ a x)) (2^230) := by
  let Q := ex (recursionAt U σ a x)
  let N := Q.imp .bot
  have v := (extra N val).right (fit ((originalViewDepth ..).trans (by decide)))
  have t := ap v (get (d:=0) List.mem_cons_self)
  have b := t.left (fit (by
    change depth (andF ((hasChild a).imp .bot) (choice U σ a x)) ≤ _
    have := choiceShort U σ a x
    simp only [depth_and,depth,hasChild,depth_ex,depth_rename,childDepth]
    omega))
  have bad := ap b (extra N yes)
  apply bad.impI.classical.enlarge
  · have s := sizeAt U σ a x
    simp only [N,Q,price,depth,depth_ex,Strong.K]
    omega
  · decide

private theorem toChild (C : MP.Context Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (tag : Pf Γ (tagged 2 a r) 0) (eq : Pf Γ (pairF b z r) 0)
    (t : Pf Γ (ex (recursionAt U σ a x)) (2^230)) :
    Pf Γ (tripleF T b σ x) (2^231) := by
  let P := recursionAt U σ a x
  let Δ := P :: Γ.map (rename Fin.succ)
  let e := bind Γ P
  have p : Pf Δ P 0 := get List.mem_cons_self
  have k := fit ((sizeAt U σ a x).trans (by decide))
  have i := p.left k
  have v := p.right k
  have C' := C.map e
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  have ta := MP.Tag.mapTag e tag
  have pa := MP.Tag.mapPair e eq
  have y := childUnique C' ta pa i
  have num : Pf Δ (number 0) 512 := by
    have v := i
    rw [childSyntax] at v
    obtain ⟨_,s,_,w⟩ := MP.parts v (by rw [← childSyntax,depth_rename,childDepth]; decide)
    exact pad (MP.parts s w).1 (by decide)
  have read := extracted h' (carry e live) num x.succ
  have got := ap (read.right (fit (by simp only [depth_and,depth,tripleDepth,originalDepth]; decide))) v
  let R := tripleF T.succ 0 σ.succ x.succ
  have B := C'.map (Force.addContext Δ R)
  have refl : Pf (R::Δ) (.eq x.succ x.succ) (2^226+200) :=
    pad (Order.AtRank.refl (by decide) B.env _) (by decide)
  have out := Probe.Logic.Equal.moveRow (i:=0) (T:=T.succ) (σ:=σ.succ) B.env
    (pad (extra R y) (by decide)) refl (get List.mem_cons_self)
  exact pad (t.exE (p:=P) (q:=tripleF T b σ x) (out.inlineProof got)
    (room (by rw [depth_ex]; have := sizeAt U σ a x; unfold P; omega))
    (room (by rw [tripleDepth];decide))) (by decide)

theorem childTriple (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512)
    (tag : Pf Γ (tagged 2 a r) 0) (zero : Pf Γ (empty z) 0) (eq : Pf Γ (pairF b z r) 0)
    (row : Pf Γ (tripleF T a σ x) 0) : Pf Γ (tripleF T b σ x) (2^232) := by
  have w : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine pad (withLookup (d:=2^231) w G (by rw [tripleDepth];decide) ?_) (by decide)
  intro m Δ f e L tb
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  have live' := carry e live
  have y := equation (A.map e) (G.map e) tb h' live' (MP.numMap e na) (f x)
  have row' := carry e row
  rw [tripleMap] at row'
  have v := ap (y.left (fit (by
    simp only [depth_and,depth,tripleDepth]; have := originalViewDepth (f U) (f σ) (f a) (f x); omega)))
    row'
  have k := carry e (appChild A na nb nr tag zero eq)
  rw [nextMap] at k
  rw [tripleMap]
  exact toChild (Gate.baseContext (A.map e) (G.map e)) h' live'
    (MP.Tag.mapTag e tag) (MP.Tag.mapPair e eq) (descend v k)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
