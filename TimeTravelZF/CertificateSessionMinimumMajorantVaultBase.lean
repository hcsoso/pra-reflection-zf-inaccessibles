import TimeTravelZF.CertificateSessionMinimumMajorantRowsCombine
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace VaultBound
open MobilePair
open Vault.Lower
open Source.Quote (form)
open Library.Encode (val)
open Minimum (frame argument)
open Minimum.Reply (indexOf)
open Service.Least (rebuilt)
variable {w x y z i j f c u d labels tape log bound : Term n}
open Path.Retain
open Reindex
open Source.Quote (num)
open Annotation (origin)
variable {a lower subBody goal receiver params proofTerm : Term n}
open Vault
def gate (lower receiver params f w ctx : Term n) :=
  let ns := Env.nums w
  Formula.conj (.eq f (tagTerm 11 lower)) (.conj (.eq (fst w) (.numeral 2))
    (.conj (.eq ns (TreeScan.push (hd ns) (tl ns)))
      (.eq ctx (TreeScan.push (Exit.neg receiver)
        (mapped Minimum.entryCode (Grid.indices (hd ns)) params)))))

def owner {ctx : Term n} (h : Proof Δ (gate lower receiver params f w ctx)) :
    Proof Δ (ProofTree.Context.equalEnv (Minimum.frame (Minimum.Reply.base w) (indexOf w)) w) := by
  have unpack := Env.unpack (Proof.refl (Δ := Δ) (Minimum.Reply.base w))
  have extended := Env.extendEq (Δ := Δ) true (Minimum.Reply.base w) (indexOf w)
  have numbers := Proof.conjLeft (Proof.conjRight (Proof.conjRight h))
  exact .conjIntro ((Proof.conjLeft extended).eqTrans (.conjLeft unpack))
    ((Proof.conjRight extended).eqTrans
      ((mapTwo .nodeCode (.refl _) (.conjRight unpack)).eqTrans numbers.symmEq))

def small {ctx : Term n} {ρ : Program 2}
    (e : Proof Δ (.eq lower (joinCode 9 (val (form (.lt (.var 0) (.var 1)))) subBody)))
    (row : Proof Δ (gate lower receiver params f (Annotation.frame t) ctx))
    (tree : Proof Δ (Parametric.valid ρ N p s log (ProofTree.Context.resume t) f x c))
    (ok : Proof Δ (Deep.ok c)) :
    Proof Δ (Internal.lower (indexOf (Annotation.frame t)) (.unary .succ (lhs x))) := by
  have src := Parametric.relabel (.refl _) (Proof.conjLeft row) (.refl _) tree
  have pair := Proof.conjRight (Parametric.number src)
  have body := Parametric.relabel (.refl _) e (.refl _) pair
  have kids := Proof.conjRight (Parametric.split body)
  have left := Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids)
  have top := Nested.Right.ArithmeticCopy.read src ok
  have middle := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight top))) (headEq _ _)
  have test := Nested.Right.ArithmeticCopy.read body middle
  have sub := Proof.impElim (Proof.conjLeft (Proof.conjRight test)) (headEq _ _)
  have fact := Proof.conjLeft (Nested.Right.ArithmeticCopy.read left (Proof.conjLeft sub))
  let w := Annotation.frame t
  let y := Minimum.frame (Minimum.Reply.base w) (indexOf w)
  have old := Proof.conjRight (ProofTree.Context.branchEnv (Δ := Δ) (counter t) w)
  have new := Proof.conjRight (owner row)
  have num := (Proof.conjRight (Env.extendEq (Δ := Δ) true (ProofTree.Context.resume t) (lhs x))).eqTrans
    ((mapTwo .nodeCode (.refl _) (old.eqTrans new.symmEq)).eqTrans
      (Proof.conjRight (Env.extendEq true y (lhs x))).symmEq)
  exact Minimum.ltPair (w := Minimum.Reply.base w) (i := lhs x) (j := indexOf w)
    (Proof.conjLeft (Truth.reframe num fact))

def packetTree (a lower goal w i x y c d : Term n) :=
  let f := joinCode 9 a (Exit.neg (tagTerm 11 lower))
  let pairTree := TreeScan.node (Cert.header f (evidencePair x y) (Minimum.frame w i) .zero) c d
  TreeScan.node (Cert.header (tagTerm 11 goal) (argument i x y) w .zero) pairTree .zero

def packet (G : TagReturn.Guard)
    (e : Proof Δ (.eq goal (joinCode 9 a (Exit.neg (tagTerm 11 lower)))))
    (yes : Proof Δ (Check.Cells.tree G s (Minimum.frame w i) a x c))
    (no : Proof Δ (Check.Cells.tree G s (Minimum.frame w i) (Exit.neg (tagTerm 11 lower)) y d)) :
    Proof Δ (Check.Cells.tree G s w (tagTerm 11 goal) (argument i x y)
      (packetTree a lower goal w i x y c d)) := by
  have both := TagReturn.combine (k := G) .zero yes no
  exact TagReturn.packNumber (k := G) .zero .zero (Parametric.relabel (.refl _) e.symmEq (.refl _) both)

def offer
    (e : Proof Δ (.eq goal (joinCode 9 a (Exit.neg (tagTerm 11 lower)))))
    (yes : Proof Δ (safeTree k labels tape s (Minimum.frame w i) a x c))
    (no : Proof Δ (safeTree k labels tape s (Minimum.frame w i) (Exit.neg (tagTerm 11 lower)) y d)) :
    Proof Δ (safeTree k labels tape s w (tagTerm 11 goal) (argument i x y)
      (packetTree a lower goal w i x y c d)) := by
  refine .conjIntro ?_
    (.conjIntro (packet Left.ReserveCheck.packetGuard e (.conjLeft (.conjRight yes)) (.conjLeft (.conjRight no)))
      (packet (Check.packetGuard k) e (.conjRight (.conjRight yes)) (.conjRight (.conjRight no))))
  refine MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 11) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro (ProofTree.inactive (by decide)) (.impIntro (PRA.under _ ?_)))))
  exact MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 9) (j := 1) (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro yes.conjLeft no.conjLeft)))
      (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide)))))
def aligned (lower t x c : Term n) :=
  let w := Annotation.frame t
  Path.Retain.rebuild .zero (Minimum.frame (Minimum.Reply.base w) (indexOf w)) (tagTerm 11 lower) x c
    .zero (ProofTree.Context.resume t) (tagTerm 11 lower)

def mobile (k : Nat) (N table p b log labels tape t x c lower proofTerm : Term n) :=
  let v := aligned lower t x c
  let w := Annotation.frame t
  let s := snapshot k p b
  Formula.imp (archived k N table p b log (size log) (Minimum.frame (Minimum.Reply.base w) (indexOf w))
    (tagTerm 11 lower) x v)
    (.imp (Tree.ok k labels tape (size tape) s v) (Tree.ok k labels tape (size tape) s proofTerm))

def guarded (G : TagReturn.Guard) (s t x c a lower proofTerm : Term n) :=
  let v := aligned lower t x c
  let w := Annotation.frame t
  Formula.imp (Check.Cells.tree G s (Minimum.frame (Minimum.Reply.base w) (indexOf w))
    (tagTerm 11 lower) x v)
    (Check.Cells.tree G s (Minimum.frame (Minimum.Reply.base w) (lhs x)) a (rhs (rhs x)) proofTerm)

def answer {ctx : Term n}
    (h : Proof Δ (gate lower receiver params f (Annotation.frame t) ctx))
    (tree : Proof Δ (archived k N table p b log (size log) (ProofTree.Context.resume t) f x c))
    (old : Proof Δ (safeTree k labels tape (snapshot k p b) (ProofTree.Context.resume t) f x c))
    (m : Proof Δ (mobile k N table p b log labels tape t x c lower proofTerm))
    (l : Proof Δ (guarded Left.ReserveCheck.packetGuard (snapshot k p b) t x c a lower proofTerm))
    (r : Proof Δ (guarded (Check.packetGuard k) (snapshot k p b) t x c a lower proofTerm)) :
    let w := Minimum.Reply.base (Annotation.frame t)
    Proof Δ (safeTree k labels tape (snapshot k p b) (Minimum.frame w (lhs x)) a
      (rhs (rhs x)) proofTerm) := by
  let w := Annotation.frame t
  let y := Minimum.frame (Minimum.Reply.base w) (indexOf w)
  have e := owner h
  have env := ProofTree.Context.branchEnv (Δ := Δ) (counter t) w
  have eq : Proof Δ (ProofTree.Context.equalEnv y (ProofTree.Context.resume t)) :=
    .conjIntro ((Proof.conjLeft e).eqTrans (Proof.conjLeft env).symmEq)
      ((Proof.conjRight e).eqTrans (Proof.conjRight env).symmEq)
  have src := Parametric.relabel (.refl _) h.conjLeft (.refl _) tree
  have l₀ := Parametric.relabel (.refl _) h.conjLeft (.refl _) old.conjRight.conjLeft
  have r₀ := Parametric.relabel (.refl _) h.conjLeft (.refl _) old.conjRight.conjRight
  exact .conjIntro ((m.impElim (PhysicalReturn.reframe eq src)).impElim
    (Vault.Lower.reframe eq src old.conjLeft))
    (.conjIntro (l.impElim (TagReturn.reframe (k := Left.ReserveCheck.packetGuard) eq l₀))
      (r.impElim (TagReturn.reframe (k := Check.packetGuard k) eq r₀)))
def entryLaw (subBody receiver params j i : Term n) :=
  let ctx := TreeScan.push (Exit.neg receiver) (mapped Minimum.entryCode (Grid.indices j) params)
  let trial := tagTerm 11 (joinCode 9 (joinCode 7 (val (num (.var 0))) (Minimum.literal i)) subBody)
  Formula.imp (Internal.lower j (.unary .succ i)) (Travel.slot ctx (.unary .succ i) (Exit.neg trial))

def result (k : Nat) (g v t a lower goal proofTerm : Term n) :=
  let dst := Generate.decode v
  let z := keyAt t
  let x := valueAt k (header g).budget (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let xs := savedXs z
  let cs := savedTrees (snd (snd (localData t))) z
  let w := Minimum.Reply.base (Annotation.frame (note z))
  let i := lhs x
  let y := Env.get xs (.unary .succ i)
  let d := rebuilt (tagTerm 11 lower) y (Minimum.frame w i) (Cert.pointer (Env.get cs (.unary .succ i)))
  let tree := packetTree a lower goal w i (rhs (rhs x)) y proofTerm d
  let f := tagTerm 11 goal
  let denial := rebuilt f (hd xs) w (Cert.pointer (Env.get cs .zero))
  Vault.checked k (snd (papers t)) (fst (localData t)) (snapshot k dst.log dst.board)
    w (Service.Least.two f (Exit.neg f)) (Service.Least.replies x xs) (Service.Least.two tree denial)

def core (k : Nat) (g v table t a lower subBody goal receiver params proofTerm : Term n) :
  let N := (header g).budget
  let dst := Generate.decode v
  let z := keyAt t
  let u := note z
  let s := snapshot k dst.log dst.board
  let w := Annotation.frame u
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  Proof Δ (.eq lower (joinCode 9 (val (form (.lt (.var 0) (.var 1)))) subBody)) →
  Proof Δ (.eq goal (joinCode 9 a (Exit.neg (tagTerm 11 lower)))) →
  Proof Δ (entryLaw subBody receiver params (indexOf w) (lhs x)) →
  Proof Δ (mobile k N table dst.log dst.board (fst (papers t)) (snd (papers t))
    (fst (localData t)) u x c lower proofTerm) →
  Proof Δ (guarded Left.ReserveCheck.packetGuard s u x c a lower proofTerm) →
  Proof Δ (guarded (Check.packetGuard k) s u x c a lower proofTerm) →
  Proof Δ (.conj (prepared k g v table t) (gate lower receiver params (Shelf.source z) w (savedCtx z))) →
  Proof Δ (result k g v t a lower goal proofTerm) := by
  intro N dst z u s w x c e eq slot m l r h
  have gate := h.conjRight
  have src := h.conjLeft.conjLeft
  have lt := small (t := u) e gate src.conjLeft src.conjRight.conjRight
  have both := h.conjLeft.conjRight.conjRight
  have yes := answer (t := u) gate src.conjLeft both.conjLeft m l r
  have ctx := gate.conjRight.conjRight.conjRight
  have tag := (mapTwo Lists.lookup ctx (.refl _)).eqTrans (slot.impElim lt)
  have first := (mapTwo Lists.lookup ctx (.refl .zero)).eqTrans (lookupFirst _ _)
  have no := Refill.prior both.conjRight tag
  have old := Refill.prior both.conjRight first
  let w₀ := Minimum.Reply.base w
  let y := Env.get (savedXs z) (.unary .succ (lhs x))
  exact Vault.Lower.clash (VaultBound.offer eq yes (Vault.Lower.deny s (Minimum.frame w₀ (lhs x)) (tagTerm 11 lower) y no))
    (Vault.Lower.deny s w₀ (tagTerm 11 goal) (hd (savedXs z)) old)

def bridge (k : Nat) (g v table t a lower subBody goal receiver params proofTerm : Term n) :=
  let N := (header g).budget
  let dst := Generate.decode v
  let z := keyAt t
  let u := note z
  let s := snapshot k dst.log dst.board
  let w := Annotation.frame u
  let x := valueAt k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  let c := Shelf.returnedTree k N (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  Formula.imp (.eq lower (joinCode 9 (val (form (.lt (.var 0) (.var 1)))) subBody))
    (.imp (.eq goal (joinCode 9 a (Exit.neg (tagTerm 11 lower))))
      (.imp (entryLaw subBody receiver params (indexOf w) (lhs x))
        (.imp (mobile k N table dst.log dst.board (fst (papers t)) (snd (papers t))
          (fst (localData t)) u x c lower proofTerm)
          (.imp (guarded Left.ReserveCheck.packetGuard s u x c a lower proofTerm)
            (.imp (guarded (Check.packetGuard k) s u x c a lower proofTerm)
              (.imp (.conj (prepared k g v table t)
                (gate lower receiver params (Shelf.source z) w (savedCtx z)))
                (result k g v t a lower goal proofTerm)))))))

def bridgeProof (k : Nat) (g v table t a lower subBody goal receiver params proofTerm : Term n) :
    Proof [] (bridge k g v table t a lower subBody goal receiver params proofTerm) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact core k g v table t a lower subBody goal receiver params proofTerm
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end VaultBound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
