import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignShift
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccTotal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWithChild

/-! # Evaluating a quantifier bound under two dummy binders

The numerical assignment gets two zero heads while the object environment
stays fixed. Open the bound's term clause once. Its totality and emission
clauses then refer to the very same output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapPair mapLit)
open Row.MP (numMap)
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d e : Nat} {Γ : List (HF.Formula n)} {P Q : HF.Formula n}
  {a b c t x z T A H S N σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

private theorem cutBound (v : Pf Γ P e) (h : Pf (P::Γ) Q d)
    (sp : depth P ≤ 2000) (sq : depth Q ≤ 2000) : Pf Γ Q (max d e+3) :=
  (v.cut h).enlarge (max_le (max_le le_rfl (Strong.fit (by rw [depth];omega))) le_rfl)
    (by omega)

/-- The two successor steps use the literal one obtained from the
bound term's displacement. Both shifts keep the assignment on σ. -/
theorem assignedTwo (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (nc : Pf Γ (number c) 0) (nb : Pf Γ (number b) 0)
    (first : Pf Γ (pairF z a c) 0) (second : Pf Γ (pairF z c b) 0)
    (old : Pf Γ (Assigned (combined Rest.rest) T σ N z a) 0) :
    Pf Γ (Assigned (combined Rest.rest) T σ N t b) (2^237+32000) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have sz := Row.Rejection.Probe.literalSizeAll t 2
  rw [numeralF] at two sz
  refine pad (Row.Unary.Alignment.takeBoth (d:=2^237+31006) two (sz.trans (by decide))
    ((assignedSize sg ..).trans (by decide)) ?_) (by decide)
  intro Δ i one next
  rw [assignedMap]
  have va := carry i old
  rw [assignedMap] at va
  let P := successor z.succ 0
  let C := Assigned (combined Rest.rest) T.succ σ.succ N.succ 0 c.succ
  let j := Force.addContext Δ P
  have step := succOfLit (B.map i).basis (mapLit i zero) one
  have vc : Pf Δ C (2^237+31003) := by
    have h : Pf (P::Δ) C (2^237+31000) :=
      assignedShift ((B.map i).map j) reg add (extra P one) (get List.mem_cons_self)
        (extra P (mapPair i first)) (extra P (numMap i nc)) (extra P va)
    exact cutBound step h (by rw [AddAdvance.succDepth];decide)
      ((assignedSize sg ..).trans (by decide))
  have h := assignedShift ((B.map i).map (Force.addContext Δ C)) reg add
    (extra C one) (extra C next) (extra C (mapPair i second))
    (extra C (numMap i nb)) (T:=T.succ) (σ:=σ.succ) (N:=N.succ) (get List.mem_cons_self)
  exact cutBound vc h ((assignedSize sg ..).trans (by decide))
    ((assignedSize sg ..).trans (by decide))

private theorem GrammarSite.boundAtStack (site : GrammarSite Γ G s Λ A H S)
    (nN : Pf Γ (number N) 0) (nt : Pf Γ (number t) 0)
    (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0)
    (grammar : Pf Γ (entryF 0 S N t x) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (valid : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N t b) 0)
    (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u, Pf Δ (.mem u (f (s 2))) 0 → Pf Δ (number u) 0 →
      Pf Δ (CanHit (combined Rest.rest) 0 (f x) (f b) u) 0 →
      Pf Δ (emission (f H) (f (s 2)) (f (s 4)) (f (s 3)) (f σ) (f N) (f t) (f x) u) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+10600) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  have child := childTerm sg site.book.ground site.law nN nt nx nb grammar live valid
  refine pad (withChild (d:=d+600) (H:=H) (U:=s 2) (T:=s 4) (D:=s 3)
    sg child sq ?_) (by omega)
  intro m Δ f i u lu nu tot emit
  have va := carry i valid
  rw [assignedMap] at va
  let L := HF.Formula.mem (f b) (f (s 2))
  have lb := Least.liveNum (site.book.map i).ground (numMap i nb)
  have ans := useTotal (a:=f b) (extra L tot) (get List.mem_cons_self)
    (extra L (numMap i nb)) (extra L va)
  let C := CanHit (combined Rest.rest) 0 (f x) (f b) u
  have out := go (Force.comp i (Force.addContext Δ C)) u (extra C lu) (extra C nu)
    (get List.mem_cons_self) (extra C emit)
  exact pad (out.inlineProof (ans.inlineProof lb)) (by omega)

attribute [local irreducible] Assigned emission CanHit entryF pairF

private theorem withPairAt (B : Tag.Supplied Γ G s Λ)
    (nz : Pf Γ (number z) 0) (na : Pf Γ (number a) 0) (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Pf Δ (number c) 0 → Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+4200) := by
  refine withNumPair (x:=z) (y:=a) (Q:=Q) (d:=d) B.basis
    (pad nz (by decide)) (pad na (by decide)) sq ?_
  intro Δ i nc first
  exact go i 0 nc first

private theorem withTwoPairs (B : Tag.Supplied Γ G s Λ)
    (nz : Pf Γ (number z) 0) (na : Pf Γ (number a) 0) (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c b, Pf Δ (number c) 0 → Pf Δ (number b) 0 →
      Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (pairF (f z) c b) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (d+8400) := by
  refine pad (withPairAt (d:=d+4200) B nz na sq ?_) (by omega)
  intro m Δ f i c nc first
  refine withPairAt (d:=d) (Q:=rename f Q) (B.map i) (numMap i nz) nc
    (by rw [depth_rename]; exact sq) ?_
  intro l Θ g j b nb second
  rw [Line.rename_comp]
  exact go (Force.comp i j) (g c) b (numMap j nc) nb (mapPair j first) second

private theorem GrammarSite.withAssignedTwo (site : GrammarSite Γ G s Λ A H S)
    (nz : Pf Γ (number z) 0) (na : Pf Γ (number a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c b, Pf Δ (number c) 0 → Pf Δ (number b) 0 →
      Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (pairF (f z) c b) 0 →
      Pf Δ (Assigned (combined Rest.rest) (f (s 4)) (f σ) (f N) (f t) b) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^237+32000)+8403) := by
  refine pad (withTwoPairs (d:=max d (2^237+32000)+3) site.book nz na sq ?_) (by omega)
  intro m Δ f e c b nc nb first second
  have va := carry e assigned
  rw [assignedMap] at va
  have v := assignedTwo (site.book.map e) site.reg site.add (mapLit e zero) (mapLit e two)
    nc nb first second va
  let C := Assigned (combined Rest.rest) (f (s 4)) (f σ) (f N) (f t) b
  have h := go (Force.comp e (Force.addContext Δ C)) c b
    (extra C nc) (extra C nb) (extra C first) (extra C second) (get List.mem_cons_self)
  have sg := combinedSize (Rest.small.trans (by decide))
  exact cutBound v h ((assignedSize sg ..).trans (by decide)) (by
    rw [depth_rename]
    exact sq)

/-- Choose both dummy stacks and a common bound value, ready for the
bounded-quantifier guard and the answer table. -/
theorem GrammarSite.withBoundTerm (site : GrammarSite Γ G s Λ A H S)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (nt : Pf Γ (number t) 0)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0)
    (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (grammar : Pf Γ (entryF 0 S N t x) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (sq : depth Q ≤ 2000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c b u, Pf Δ (number c) 0 → Pf Δ (number b) 0 →
      Pf Δ (pairF (f z) (f a) c) 0 → Pf Δ (pairF (f z) c b) 0 →
      Pf Δ (.mem u (f (s 2))) 0 → Pf Δ (number u) 0 →
      Pf Δ (CanHit (combined Rest.rest) 0 (f x) b u) 0 →
      Pf Δ (emission (f H) (f (s 2)) (f (s 4)) (f (s 3)) (f σ) (f N) (f t) (f x) u) 0 →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^237+31000)+22000) := by
  refine pad (site.withAssignedTwo (d:=d+10600) nz na zero two assigned sq ?_) (by omega)
  intro m Δ f i c b nc nb first second va
  have child := carry i grammar
  rw [entryMap] at child
  refine (site.map i).boundAtStack (d:=d) (numMap i nN) (numMap i nt) (numMap i nx)
    nb child (carry i live) va (by rwa [depth_rename]) ?_
  intro l Θ g j u lu nu hit emit
  rw [Line.rename_comp]
  exact go (Force.comp i j) (g c) (g b) u (numMap j nc) (numMap j nb)
    (mapPair j first) (mapPair j second) lu nu hit emit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
