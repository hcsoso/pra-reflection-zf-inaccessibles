import TimeTravelZF.BoundaryTIVolumeScan
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable (b : Book) {q : Program 3}

def accept (q : Program 3) {p : List Bool} {z : Site} (path : Reach (start b) p z) :
    Proof Δ (provesAt (rule b q) (code z) (val (Source.Quote.contextP z.gamma))) :=
  quoted b q p path.mem (exactAddress b path).symmEq
    (Library.Encode.liveRaw _ _) (Stock.addressContext _ _ _ _)

def atRoot (q : Program 3) :
    Proof Δ (provesAt (rule b q) (lowered (ClosedUse.raw b.closed))
      (push (ClosedUse.form b.bad) .zero)) :=
  quoted b q [] (Library.rootPath _) (.refl _) (Library.lowerLive _)
    ((lowerContext _).eqTrans (ClosedUse.rawCtx b.closed))

theorem readValid {p : List Bool} (h : p ∈ entries b) :
    let z := p.foldl Library.advance (start b)
    Reach (start b) p z ∧ z.Valid := by
  obtain ⟨z,hz⟩ := Library.reachable h 0 0 [b.bad]
  have hit : Reach (start b) p z := hz
  dsimp only
  rw [hit.read]
  exact ⟨hit,hit.valid (valid b)⟩

def dispatch (ok : Proof Δ (provesAt (rule b q) x g))
    (normal : Proof Δ (.imp (provesAt q x g) R))
    (quotes : ∀ (p : List Bool) (z : Site), Reach (start b) p z → z.Valid →
      Proof Δ (.imp (.conj (.eq x (code z)) (.eq (ctx x) g)) R)) :
    Proof Δ R := by
  refine cases b ok normal ?_
  intro p mem
  have h := readValid b mem
  refine .impIntro (.impElim (PRA.under _ (quotes p _ h.1 h.2)) ?_)
  let test := Formula.conj (.eq x (address b p)) (.eq (ctx x) g)
  have both : Proof (test :: Δ) test := .logical (.premise .zero)
  exact .conjIntro ((Proof.conjLeft both).eqTrans (exactAddress b h.1)) (.conjRight both)

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
