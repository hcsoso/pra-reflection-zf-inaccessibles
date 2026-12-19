import TimeTravelZF.BoundaryTITransferIndex
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Index
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable {q : Program 3}
def legacy (q : Program 3) : Program 3 := (scan q).apply₁ (.proj 0)
def rule (q : Program 3) := eitherP (legacy q) (lookup entries)
def legacyEq (q : Program 3) (x l r : Term n) : Proof Δ (.eq (.ternary (legacy q) x l r)
    (.unary (scan q) x)) :=
  unaryComp _ _ (input x l r) (currentEq x l r)

def promote (ok : Proof Δ (provesAt q x g)) : Proof Δ (provesAt (rule q) x g) := by
  have parts := recover ok
  have src := Proof.conjRight parts
  exact enter ((atLive (rule q) (liveOf src)).eqTrans ((branchEq (legacy q) (lookup entries) x _ _).eqTrans
      (firstChoice _ ((legacyEq q _ _ _).eqTrans src)))) (.conjLeft parts)

def quoted (q : Program 3) (e : Key) (mem : e ∈ entries) (eq : Proof Δ (.eq x (address e)))
    (live : Proof Δ (nonzeroTerm x)) (same : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (provesAt (rule q) x g) :=
  enter ((atLive (rule q) live).eqTrans ((branchEq (legacy q) (lookup entries) x _ _).eqTrans
    (secondChoice _ (intro entries e _ _ mem eq)))) same

def Cases (Δ : List (Formula n)) (x g : Term n) (R : Formula n) :=
  ∀ e ∈ entries, Proof Δ (.imp (.conj (.eq x (address e)) (.eq (ctx x) g)) R)

def cases (ok : Proof Δ (provesAt (rule q) x g))
    (normal : Proof Δ (.imp (provesAt q x g) R)) (quotes : Cases Δ x g R) :
    Proof Δ R := by
  have parts := recover ok
  refine branchCases (a := (legacy q)) (b := lookup entries) (x := x) (.conjRight parts) ?_ ?_
  · exact .impIntro (.impElim (PRA.under _ normal) (enter
      ((legacyEq q _ _ _).symmEq.eqTrans assumeEq) (PRA.under _ (.conjLeft parts))))
  · refine .impIntro (elim (x := x) (l := .unary (scan (rule q)) (lhs x))
      (r := .unary (scan (rule q)) (rhs x)) entries assumeEq ?_)
    intro e mem
    exact .impIntro (.impElim (PRA.under _ (PRA.under _ (quotes e mem)))
      (.conjIntro assumeEq (PRA.under _ (PRA.under _ (.conjLeft parts)))))


def accept (q : Program 3) {j : Idx} {p : List Bool} {z : Site} (path : Reach (start j) p z) :
    Proof Δ (provesAt (rule q) (code z) (val (Source.Quote.contextP z.gamma))) :=
  quoted q (j,p) ((listed j p).mpr path.mem) (exactAddress path).symmEq
    (Library.Encode.liveRaw _ _) (Stock.addressContext _ _ _ _)

def atRoot (q : Program 3) (j : Idx) :
    Proof Δ (provesAt (rule q) (lowered (ClosedUse.raw (entry j).closed))
      (push (ClosedUse.form (entry j).bad) .zero)) :=
  quoted q (j,[]) ((listed j []).mpr (Library.rootPath _)) (.refl _) (Library.lowerLive _)
    ((lowerContext _).eqTrans (ClosedUse.rawCtx (entry j).closed))
theorem readValid {j : Idx} {p : List Bool} (h : (j,p) ∈ entries) :
    let z := p.foldl Library.advance (start j)
    Reach (start j) p z ∧ z.Valid := by
  obtain ⟨z,hz⟩ := Library.reachable ((listed j p).mp h) 0 0 [(entry j).bad]
  have hit : Reach (start j) p z := hz
  dsimp only
  rw [hit.read]
  exact ⟨hit,hit.valid (valid j)⟩

def dispatch (ok : Proof Δ (provesAt (rule q) x g))
    (normal : Proof Δ (.imp (provesAt q x g) R))
    (quotes : ∀ (j : Idx) (p : List Bool) (z : Site), Reach (start j) p z → z.Valid →
      Proof Δ (.imp (.conj (.eq x (code z)) (.eq (ctx x) g)) R)) :
    Proof Δ R := by
  refine cases ok normal ?_
  rintro ⟨j,p⟩ mem
  have h := readValid mem
  refine .impIntro (.impElim (PRA.under _ (quotes j p _ h.1 h.2)) ?_)
  let test := Formula.conj (.eq x (address (j,p))) (.eq (ctx x) g)
  have both : Proof (test :: Δ) test := .logical (.premise .zero)
  exact .conjIntro ((Proof.conjLeft both).eqTrans (exactAddress h.1)) (.conjRight both)

end TimeTravelZF.Inaccessible.Induction.Transfer.Index
