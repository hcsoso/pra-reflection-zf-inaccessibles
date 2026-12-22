import TimeTravelZF.CertificateSessionMinimumSeedProposalMainRule
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterBad
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open FixedLookup.NumberGate (truthAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.Prune (peel)
open FixedBook (full)
open Slot (registerNode registerContext)


open Dynamic.Session.PhysicalLaunch
open ProofPort (Stack statement stack)
open NumberSite.DynamicSite.Callback.MountedMenu (useBatch)
open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Pattern (Slots)
open Uniform (hypotheses)
open Uniform.Fields.SeedScanner (Engines)
variable {F : Term 2 → Slot 2} {G : Term 2 → Term 2} {w : Term 2} {σ : Slots 2 31}
variable {L : HistoryInduction.Language} {d : Nat}



namespace ForEngine.Outer.Main
open Script.Scan
open Dynamic.Session
open TreeScan.Library
variable {t : Slot 2}

open Lowering
open Uniform.Fields.SeedScanner
open Template (Row HistoryRow)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
variable {g f l a b c : Term n}

def machine (p q : Program 3) :=
  Internal.gate current (cellP 1 (fixed 1 (nodeCode.apply₂ p (.zero 3))) contextP q (.zero 3))
    (contextMember.apply₂ contextP p)

def unfolded (x f l : Term n) :=
  let g := Term.unary contextOf x
  condition x (unaryCell 1 (TreeScan.push f .zero) g l) (.binary contextMember g f)

def expose (p q : Program 3) (τ : Fin 3 → Term n) :
    ArithmeticRow Δ (.eq (.app (machine p q) τ) (unfolded (τ 0) (.app p τ) (.app q τ))) := by
  have a : ArithmeticRow Δ (.eq (.app current τ) (τ 0)) :=
    ⟨.equation (.proj 0 τ),fun _ _ => trivial⟩
  have v := ArithmeticRow.unaryApp contextOf a
  have z : ArithmeticRow Δ (.eq (.app (.zero 3) τ) .zero) :=
    ⟨.equation (.zero τ),fun _ _ => trivial⟩
  have o := ArithmeticRow.numeral (Δ := Δ) τ 1
  have i := ArithmeticRow.refl (Δ := Δ) (.app p τ)
  have j := ArithmeticRow.refl (Δ := Δ) (.app q τ)
  have op := ArithmeticRow.binaryApp .nodeCode o (.binaryApp .nodeCode i z)
  have cell := ArithmeticRow.binaryApp .nodeCode (.binaryApp .pairCode o (.binaryApp .pairCode op v))
    (.binaryApp .pairCode j z)
  exact .ternaryApp .ifZero (.binaryApp .sub a cell)
    (.ternaryApp .ifZero (.binaryApp .sub cell a) (.binaryApp contextMember v i) z) z

def parsed (x g f l : Term n) :=
  Formula.conj (.eq x (unaryCell 1 (TreeScan.push f .zero) g l)) (TreeScan.present g f)
def law (x g a b f l : Term n) :=
  Formula.imp (.eq (TreeScan.ctx x) g) (.imp (.eq a f) (.imp (.eq b l)
    (.imp (.eq (unfolded x a b) .one) (parsed x g f l))))

def fixedProof (x g a b f l : Term n) : Proof [] (law x g a b f l) := by
  let Γ := [Formula.eq (unfolded x a b) .one,Formula.eq b l,Formula.eq a f,Formula.eq (TreeScan.ctx x) g]
  have h : Proof Γ (.eq (unfolded x a b) .one) := .logical (.premise .zero)
  have el : Proof Γ (.eq b l) := .logical (.premise (.succ .zero))
  have ef : Proof Γ (.eq a f) := .logical (.premise (.succ (.succ .zero)))
  have eg := (contextEq (Δ := Γ) x).eqTrans
    (show Proof Γ (.eq (TreeScan.ctx x) g) from .logical (.premise (.succ (.succ (.succ .zero)))))
  have v := acceptZero h
  have k := acceptZero v.conjRight
  have cx := bothSubZero v.conjLeft k.conjLeft
  have op := mapTwo .nodeCode (.refl (.numeral 1)) (mapTwo .nodeCode ef (.refl .zero))
  have cell := mapTwo .nodeCode (mapTwo .pairCode (.refl (.numeral 1)) (mapTwo .pairCode op eg))
    (mapTwo .pairCode el (.refl .zero))
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (.conjIntro (cx.eqTrans cell) ((mapTwo contextMember eg ef).symmEq.eqTrans k.conjRight)))))

def schema := law (.var (n := 6) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def width := Slot.formulaPeak schema + 1

def unpack (cap : width ≤ t.arity) (x g a b f l : Term n) : Procedure t Δ (law x g a b f l) := by
  let σ : Fin 6 → Term n := Fin.cases x (Fin.cases g (Fin.cases a (Fin.cases b
    (Fin.cases f (Fin.cases l Fin.elim0)))))
  have h : Procedure t Δ (schema.subst σ) := .fixed σ (fixedProof _ _ _ _ _ _) cap
  simp only [schema,law,parsed,unfolded,condition,TreeScan.ctx,TreeScan.fields,hd,
    unaryCell,Stock.cellTerm,tagTerm,TreeScan.push,TreeScan.present,Formula.subst,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst] at h
  exact h

def implication (p q : Program 3) (τ : Fin 3 → Term n) (g f l : Term n) :=
  Formula.imp (.eq (.app p τ) f) (.imp (.eq (.app q τ) l)
    (.imp (.conj (.eq (TreeScan.ctx (τ 0)) g) (.eq (.app (machine p q) τ) .one))
      (parsed (τ 0) g f l)))

def parse (gt : 3 < t.arity) (cap : width ≤ t.arity)
    (p q : Program 3) (τ : Fin 3 → Term n) (g f l : Term n) :
    Procedure t [] (implication p q τ g f l) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  apply Procedure.impElim (A := Formula.eq (unfolded (τ 0) (.app p τ) (.app q τ)) .one)
  · exact (((unpack cap _ g _ _ f l).impElim (.conjLeft (.logical (.premise .zero)))).impElim
      (.logical (.premise (.succ (.succ .zero))))).impElim (.logical (.premise (.succ .zero)))
  · exact Procedure.chainEq gt (.symm gt (.small gt (expose p q τ))) (.conjRight (.logical (.premise .zero)))

end ForEngine.Outer.Main
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
