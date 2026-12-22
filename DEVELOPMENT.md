# Development notes

These notes record intermediate proof obligations and earlier approaches.
Statements about remaining work refer to the stage being described.
See the [current theorem statements and scope](README.md) for the final interface.

# Drawing games for set theories

The current milestone covers ZF and then ZF with each fixed finite
number of inaccessible cardinals. The consistency reduction uses
primitive recursive stopping. Full arithmetic reflection uses
arithmetic induction on histories. A separate goal is to certify
the uniform proof generator in PRA.

## Finitary reduction for each boundary count

The [combined proof](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchComplete.lean)
exports the following results in `TimeTravelZF.Inaccessible.Finitary`.
For each fixed natural number `n`, including zero, `legalPlays n` is a
closed PRA deduction quantified over the proof code and play length.
The budget is one plus the output of `budgetPred n`. The schedule is
`strategy n`. The proof uses the manuscript game and the project's
`Theory.refute n` checker.

`sound n` derives consistency in PRA from the single stopping instance
for that schedule. `consistency n` applies the stopping scheme.
`universalInPRA` and `universal` give the corresponding deductions for
each universally quantified bounded matrix with number parameters.

## Full arithmetic reflection

[arithmeticReflection](TimeTravelZF/BoundaryTIProvenanceFrozenReflection.lean)
constructs a closed deduction of `Theory.reflection k m T` in PRA with
arithmetic induction on histories for each boundary count `k` and each
signed arithmetic formula `T` with arity at most `m`. The construction
accepts extra number parameters. Proving in PRA that a single primitive
recursive function produces these deductions on formula codes remains open.

### What does a reflection proof let us trust?

Fix a boundary count $n$. Write $T_n$ for the set theory studied here
and $U_n$ for PRA plus arithmetic induction on the game histories
$H_n$. The question is how to justify an arithmetic conclusion of
$T_n$ using only reasoning we accept in $U_n$.

Start with one arithmetic sentence $A$ and a concrete $T_n$-proof $p$
of its set-theoretic translation. PRA can verify the finite check of
$p$. This gives the premise of the reflection instance
$\mathrm{Pr}_{T_n}(\ulcorner A\urcorner)\to A$, where the provability
predicate includes the translation. Modus ponens then gives a
$U_n$-proof of $A$. Anyone who independently checks that proof can
use it without trusting the program on any other input.

### What changes when we ask for every formula?

**Full arithmetic reflection** is a scheme. For each arithmetic
formula $\varphi(\vec x)$ the construction gives a deduction

$$
U_n\vdash
\underbrace{\forall\vec x\,
  \bigl(\mathrm{Pr}_{T_n}(\ulcorner\varphi(\overline{\vec x})\urcorner)
  \to\varphi(\vec x)\bigr)}_{\mathrm{Refl}_{T_n}(\varphi)}.
$$

The number parameters are quantified **inside** the deduction. The
choice of formula is made **outside** it, in Lean. The implementation
also quantifies over the purported proof code explicitly. This is
equivalent to using existential provability in the antecedent.

**Internal certification** asks whether PRA itself can verify the
general claim. Let $c$ encode a formula and its parameter count, and
let $R_n(c)$ compute the code of its reflection instance. The claim is

$$
\mathrm{PRA}\vdash\forall c\,
  \bigl(\mathrm{Form}(c)\to\exists p\,
  \mathrm{Proof}_{U_n}(p,R_n(c))\bigr).
$$

Here PRA quantifies over finite strings encoded by numbers. It can
check whether a proof ends in the requested formula without a truth
predicate for arbitrary arithmetic formulas.

**The certified proof generator** makes the witness explicit. The
target is a primitive recursive function $F_n$ and a PRA deduction of

$$
C_n := \forall c\,
  \bigl(\mathrm{Form}(c)\to
  \mathrm{Proof}_{U_n}(F_n(c),R_n(c))\bigr).
$$

### Why ask for a finite PRA certificate?

A Lean proof about numbers can use reasoning beyond PRA. To make the
uniform justification independently checkable, the desired evidence
is a concrete code $q$ with
$\mathrm{Proof}_{\mathrm{PRA}}(q,\ulcorner C_n\urcorner)=1$.
A separate checker could verify the steps of $q$ against the rules of
PRA and confirm its exact conclusion. That would let a reader use
Lean for proof discovery while relying on the finite check and PRA
for the uniform syntactic claim. The scheme above is implemented.
The certified generator and independently checkable certificate
remain goals.

This separates two questions. Checking $q$ establishes that PRA
derives the compiler guarantee. To conclude that the resulting
arithmetic theorems are true, we still need to accept PRA's reasoning
and the validity of arithmetic induction on $H_n$. The certificate
does not establish that induction principle. The primitive recursive
stopping principle used for consistency is a separate assumption.

### How the proof checker is built

The [deduction encoding](TimeTravelZF/CertificateProof.lean) assigns the
same tag to universal introduction with empty context and to universal
quantification. One primitive recursive program therefore closes both
the proof and the formula. The [checker](TimeTravelZF/CertificateScan.lean)
reads the child at a strictly smaller code, checks its width and empty
context, and removes one free slot. A closed PRA proof verifies this
operation for any number of binders, including zero.

[Implication introduction](TimeTravelZF/CertificateIntro.lean) discharges
the first hypothesis of the checked child. The PRA proof combines that
step with closure. For reflection the width is the number of parameters
plus one for the proof code. [The numerical equivalence](TimeTravelZF/CertificateReflection.lean)
requires correctness at the open child.

[Modus ponens](TimeTravelZF/CertificateMP.lean) reads two strictly earlier
entries. It compares the antecedent and reconstructs the entire expected
major sequent, including width and context. [The combined checker](TimeTravelZF/CertificateExact.lean)
is sound and complete conditional on three numerical specifications.
These cover PRA proof checking, recognition of history induction instances,
and lifting a nonempty context under a binder. [The assembly deductions](TimeTravelZF/CertificateAssembly.lean)
use these subprograms inside PRA.

The [syntax checks](TimeTravelZF/CertificateContext.lean) recognize
programs, vectors, terms, formulas and contexts at their declared widths.
[Context lifting](TimeTravelZF/CertificateScope.lean) shifts only free
variables. [The history axiom checker](TimeTravelZF/CertificateTI.lean)
rebuilds the full instance from its budget and property, shifting past
the new history when testing extensions. Its correctness and the context
comparison reduce checker exactness to the arithmetic proof checker.

Every arithmetic node now records the full sequent so the
[bottom-up checker](TimeTravelZF/CertificateGuard.lean) can verify changes
in the context. [Rule dispatch](TimeTravelZF/CertificateRows.lean)
reduces soundness to a local condition at each tag. The local proofs
cover hypotheses, implication, conjunction, absurdity, Peirce's law,
universal introduction, existential elimination, reflexivity and the
successor axioms. The remaining rules use
[capture-avoiding substitution](TimeTravelZF/CertificateSubstitution.lean),
[defining equations](TimeTravelZF/CertificateEquationCheck.lean) and
[quantifier-free induction](TimeTravelZF/CertificateInduction.lean).

[Checker exactness](TimeTravelZF/CertificateComplete.lean) now covers all
18 arithmetic tags and every history-induction rule. The primitive
recursive checker accepts a number at a specified formula and width
exactly when it encodes a deduction with empty context. For each valid
arithmetic code and parameter count, [checkedAt](TimeTravelZF/CertificateChecked.lean)
constructs such a certificate in Lean. The proof that a primitive
recursive generator succeeds uniformly inside PRA is still open.

The [target program](TimeTravelZF/CertificateTarget.lean) computes the
code of the reflection sentence directly from the number of parameters
and the signed formula code. [The uniform deduction](TimeTravelZF/CertificateGoal.lean)
reduces both the two-input version and the unary version at the least
arity to one open obligation. Given a valid formula code and a parameter
bound, PRA must check the generated proof of its translated formula in
the single-hypothesis context containing the set-theoretic proof check.
[Classical restoration](TimeTravelZF/CertificateRestore.lean) builds this
deduction from a refutation with the negated conclusion added. The
[compiler](TimeTravelZF/CertificateReduction.lean) converts the resulting
symbolic proof term into a binary primitive recursive program. The
refutation and the two syntax checks remain obligations inside PRA.
[The premise check](TimeTravelZF/CertificatePremise.lean) now discharges
the context obligation. Quantifier-free induction verifies numeral encoding
and the full parameter tuple at symbolic width. The outstanding obligations
are the syntax of the translated conclusion and the refutation itself.
[Constructor proofs](TimeTravelZF/CertificateTranslateCases.lean) now
verify all local cases of the syntax obligation in PRA. Combining them
requires induction on the coded source, including inversion of the arity test.
[The uniform syntax deduction](TimeTravelZF/CertificateFormInduction.lean)
now supplies that induction. A primitive recursive prefix test records
success at every smaller address. Two quantifier-free inductions justify
reading the prefix and extending it. The address decreases even when
entering a quantifier increases the depth. Both syntax checks are now
discharged, leaving the construction and PRA verification of the refutation.
[The history induction rule](TimeTravelZF/CertificateMaximum.lean)
is now verified on symbolic budgets and properties. The
[conditional generator](TimeTravelZF/CertificateHistoryPlan.lean)
requires a well-formed budget and family, a deduction that the family
has a member, and a deduction that it has no maximal member. Constructing
those four inputs uniformly from the source code remains open.
[The budget generator](TimeTravelZF/CertificateFuelCode.lean) computes
the price for an input at variable zero. The actual seed uses a compiled root.
[PRA verifies](TimeTravelZF/CertificateFuelPrice.lean) its syntax even
with symbolic grade. The family, seed and escape deductions remain open.
[The root-dependent budget](TimeTravelZF/CertificateRootPrice.lean)
applies the generated price to the root term. The [family compiler](TimeTravelZF/CertificateFamilyPlan.lean)
uses this same input in the header and the lookup table. Its correctness
proof covers capture-avoiding substitution through all 29 archive slots.
The root and three variable components still need uniform generators.
These components check the saved answers, the available credit and the
journal. The initial membership and escape proofs also remain open.
[The archive compiler](TimeTravelZF/CertificateArchive.lean)
builds the credit check and the signed answer table from the gate
and a generator for each individual claim. The table enumerator keeps
duplicate occurrences and the fold computes their original indices.
The correctness and syntax proofs still require the gate, claim and
journal generators and the root term.
[The individual claim](TimeTravelZF/CertificateClaimShell.lean)
has two witnesses. The source symbol generator computes the code of
the auxiliary quoting program. The slot compiler relates frame lookups
to successive tuple projections, with a PRA proof for arbitrary arity.
The remaining claim component interprets the signed formula on that tuple.
[CertificateClaimGenerator](TimeTravelZF/CertificateClaimGenerator.lean) completes this component.
Under d binders the translator keeps indices below d bound and reads the other
indices from the packed tuple at slot d. Lean checks exactness on signed formulas
and a PRA deduction of syntactic validity at every positive width, including
the fallback to falsity for malformed input.
[CertificateGuardedPlan](TimeTravelZF/CertificateGuardedPlan.lean) constructs the
history plan from three numerical inputs for the root program, gate and journal.
The budget and family have PRA syntax proofs for all inputs. Exact inputs recover
the funded root under each binder and the corresponding budget and history property.
The seed and escape certificates remain premises of the uniform checking theorem.
[CertificateInnerScript](TimeTravelZF/CertificateInnerScript.lean) reduces the root
program calculation to generating the inner tuple script. The numerical compiler
translates arithmetic term syntax to program syntax. A second scan builds the
denial under binders, substituting the corresponding numeral for each parameter.
[CertificateTupleScript](TimeTravelZF/CertificateTupleScript.lean) generates the
translated matrix and the tuple script around the inner cut. A forward pass
saves each context while opening parameters in reverse order. A second pass
reconstructs the enclosing deductions. Both passes include the empty tuple.
[CertificateGroupCut](TimeTravelZF/CertificateGroupCut.lean) generates the
inner cut formula and the deduction from its denial. This includes the
interpreted matrix, the least inductive set and all parameter representations.
The other premise of this cut requires the closed book and its specialization.
[CertificateBookInsert](TimeTravelZF/CertificateBookInsert.lean) constructs the
closed sentence, quotes it as a binary program and opens the specialization
context. The remaining inputs to the root are the address of the closed
derivation and the specialization chain.
[CertificateChainBack](TimeTravelZF/CertificateChainBack.lean) generates all
number specializations. A scan through auxiliary formulas tracks the number
of bound variables and shifts the free parameters to their current slots.
The chain now needs the refutation under the object quantifiers.
[CertificateObjectRoot](TimeTravelZF/CertificateObjectRoot.lean) supplies that
refutation. The renaming scan distinguishes object and number binders, and
the two passes build all object instances and their enclosing cuts. The
specialization chain is now generated from the parameter count and sentence
code alone. The root still requires the closed derivation address.
[CertificateOpenPlan](TimeTravelZF/CertificateOpenPlan.lean) calculates the
context of the arithmetic transfer deduction and rebuilds the address of every
surrounding inference. This includes the context lifts at both kinds of
witness. The address of the transfer deduction itself remains an input.
[CertificateTraversalBound](TimeTravelZF/CertificateTraversalBound.lean) gives a primitive recursive stack evaluator for calls whose contexts change on descent. Its correctness proof allows arbitrary suspended calls and pads the run only after the outermost return.
[CertificateDescendFinal](TimeTravelZF/CertificateDescendFinal.lean) verifies recursive transfer through arbitrary signed formulas given the atomic deductions and the two binder wrappers. Negation reverses direction. Conjunction sends distinct assumptions to the children. Binding lifts both parts of the context and increments the width.
[CertificateBinderReader](TimeTravelZF/CertificateBinderReader.lean) reconstructs the reading direction of an existential transfer given the address of the member-index deduction. The reconstruction keeps the substituted numerical formula at the instantiation and the actual saved context at each weakening.
[CertificateBinderWriter](TimeTravelZF/CertificateBinderWriter.lean) verifies the giving direction and combines both directions. It constructs the bank and row supply branches, verifies the reversal of the two context shifts, and leaves three side deductions to generate, namely memberIndex, representedMember and rowRep.
[CertificateVarying](TimeTravelZF/CertificateVarying.lean) proves that a fixed erased tree can be addressed at every generated context and handles varying saved contexts under weakening. [CertificateVaryingRow](TimeTravelZF/CertificateVaryingRow.lean) reduces rowRep at zero to interpreted reflexivity at zero.
[CertificateVaryingRefl](TimeTravelZF/CertificateVaryingRefl.lean) discharges that reflexivity obligation and constructs the row address family. The vary_tree tactic follows derivation constructors and leaves the equality of contexts across casts to the kernel-checked proof.
[CertificateVaryingTransport](TimeTravelZF/CertificateVaryingTransport.lean) proves that erasing raw congruence removes the ambient width and scope bounds. The tactic reuses this result for interpreted equality. [CertificateVaryingTest](TimeTravelZF/CertificateVaryingTest.lean) compiles a conditional on membership in a varying context. The two branches are verified on their respective subtypes. [CertificateVaryingBank](TimeTravelZF/CertificateVaryingBank.lean) gives the bank index deduction for the reading binder.
[CertificateVaryingInductive](TimeTravelZF/CertificateVaryingInductive.lean) verifies the inductiveness deduction for a bank at slot zero. The proof generates addresses for the empty and successor cases, sharing the uniform agreement and row equivalence results.
[CertificateVaryingIndex](TimeTravelZF/CertificateVaryingIndex.lean) discharges ReadAux. It generates the inclusion proof at varying object width, including both instantiations of the least-inductive-set clause, and combines it with the bank index and inductiveness deductions.
[CertificateVaryingGive](TimeTravelZF/CertificateVaryingGive.lean) completes both binder directions. The minimum argument in [CertificateVaryingRows](TimeTravelZF/CertificateVaryingRows.lean) generates the least-number instruction, its numerical instances and both branches at the current object width. The resulting wrapper works for either direction and an arbitrary recursive child address.
[CertificateVaryingZero](TimeTravelZF/CertificateVaryingZero.lean) supplies a single zero-term instruction for both transfer directions and both output positions. [CertificateVaryingSlots](TimeTravelZF/CertificateVaryingSlots.lean) codes the variable input and output representatives and their comparison, including the change of offset under object binders.
[CertificateVaryingVariable](TimeTravelZF/CertificateVaryingVariable.lean) generates both variable deductions uniformly in the input index and offset. The proof uses [CertificateVaryingJoin](TimeTravelZF/CertificateVaryingJoin.lean) for equality with three varying positions and [CertificateVaryingNumber](TimeTravelZF/CertificateVaryingNumber.lean) for the least-number instruction at a varying term.
[CertificateVaryingEngine](TimeTravelZF/CertificateVaryingEngine.lean) proves the traversal rules for variables, zero and successor. The transfer at a successor computes its recursive context before descending, then consumes the returned address. [CertificateVaryingValue](TimeTravelZF/CertificateVaryingValue.lean) recovers the value predicate at every offset at least two by shifting the two initial value graphs. Addition and multiplication still require their binary rules.
[CertificateVaryingTraversal](TimeTravelZF/CertificateVaryingTraversal.lean) checks the recursive assembly of both binary rules. It reduces the remaining term traversal to Finish.Ends for addition and multiplication at slots zero and one. Each case asks for the addresses of the two trace deductions at the particular output context. The primitive recursive routing, child contexts, and witness choices are already supplied.
[CertificateVaryingTemplate](TimeTravelZF/CertificateVaryingTemplate.lean) generates the transport proof for an interpreted graph relation at arbitrary widths by induction on the source formula.
[CertificateVaryingGrowth](TimeTravelZF/CertificateVaryingGrowth.lean) supplies uniform proof addresses once the extended graph and old trace are available. The proof separates the old indices from the new boundary and recovers the two coordinates of a presented pair.
[CertificateVaryingConstruct](TimeTravelZF/CertificateVaryingConstruct.lean) supplies uniform addresses for the full construction of addition and multiplication traces. The two numerical inputs may vary independently. The replay tactic recovers context equalities from the original congruence proofs, and Lean checks each recovered proof against its new goal.
[CertificateVaryingTerms](TimeTravelZF/CertificateVaryingTerms.lean) closes the arithmetic term traversal. A single primitive recursive program supplies the addresses in both directions for every term, including nested sums and products. This is a component of the reflection generator. Verification of the generated reflection proofs in PRA remains open.
[CertificateUniformRoot](TimeTravelZF/CertificateUniformRoot.lean) combines the two atomic comparisons with formula descent and binder handling. For each fixed number of boundaries, a binary primitive recursive term produces the exact specialized root program code from a parameter bound and a formula code. The proof covers all bounds at least the formula arity.
[CertificateGateChain](TimeTravelZF/CertificateGateChain.lean) constructs the exact gate program from the ordered catalogue of least-number bodies. The compiler preserves repeated occurrences. Generating this catalogue from the translated proof is a separate obligation.
[CertificateCatalogueGate](TimeTravelZF/CertificateCatalogueGate.lean) discharges that obligation. The decoder handles only the literal, node and pair programs used in proof addresses. Lowering the decoded address before enumerating its requests preserves the branch order of the actual lowered tree. The resulting gate agrees with the reflection engine for every admissible arithmetic input.
[CertificateScannerBook](TimeTravelZF/CertificateScannerBook.lean) constructs the controller from the specialized menu and the formula transfer. It enumerates the actual paths through the lowered proof, follows them from the root, and compiles the lookup table in the original order. The specialized menu still needs its own uniform generator.
[CertificateMenuFormula](TimeTravelZF/CertificateMenuFormula.lean) generates the principal formula and its instance from codes for the saved terms. Simultaneous substitution preserves the order of the saved list, with the new argument prepended only for the instance. Generating the saved list and assembling the menu remain open.
[CertificateMenuBook](TimeTravelZF/CertificateMenuBook.lean) closes both obligations. For each boundary count a single arithmetic term computes the exact controller program code from the arity bound and signed formula code. The induction handles an empty menu as well as each successive rule. The journal and the endpoint proof certificates remain open.
[CertificateJournalFields](TimeTravelZF/CertificateJournalFields.lean) proves that one triple of arithmetic terms per boundary count generates the root symbol, gate and journal for every signed formula at every permitted arity. The exact journal contains the actual controller and fuel program. The endpoint certificates and the internal proof check remain open.
[CertificateEndpointAccess](TimeTravelZF/CertificateEndpointAccess.lean) verifies both initial hypotheses under the actual refutation context. [CertificateEndpointLogic](TimeTravelZF/CertificateEndpointLogic.lean) and [CertificateEndpointQuantifier](TimeTravelZF/CertificateEndpointQuantifier.lean) verify the arithmetic checker on symbolic rows for modus ponens, conjunction and all four quantifier rules. The existential case reads the minor premise under the lifted context with the opened body at the head.
[CertificateTemplateProof](TimeTravelZF/CertificateTemplateProof.lean) transfers a PRA proof tree to a numerical certificate and an internal PRA proof of its acceptance. The source arity and target width may differ. The interpretation must respect binding, instantiation, zero and successor, and must justify the defining equations used by that tree. The proof covers every constructor, including equality replacement and quantifier-free induction. Instantiating these hypotheses for the variable reflection proofs remains open.
[CertificateWalkNumerals](TimeTravelZF/CertificateWalkNumerals.lean) supplies the binder and numeral laws for fixed program symbols with varying term slots. PRA checks the two recursive traversals, including the lifted argument at matching indices and the extra shift under quantifiers. The remaining inputs to this compiler are the slot laws and the defining equations used by the given proof. The reflection endpoints still require concrete instances.
[CertificateEquationDischarge](TimeTravelZF/CertificateEquationDischarge.lean) removes the equation obligations for every fixed PRA derivation. The numerical checker reads each projected argument, constructs the composition vector and checks both recursion clauses. The resulting compiler accepts variable term slots satisfying the syntax and binding laws. It still needs the reflection-specific instances and the parts that vary with the formula.
[CertificateRootPriceProof](TimeTravelZF/CertificateRootPriceProof.lean) applies the compiler to the actual header budget deduction. Two quantifier-free inductions control the variable-length root argument vector. The resulting proof relates the header budget to the successor of the generated amount, including the guarded root fallback. Its ambient context must still support lifting through arbitrary binders.
[CertificateLiftAmbient](TimeTravelZF/CertificateLiftAmbient.lean) now supplies that context. A simultaneous induction inside PRA proves weakening for symbolic formulas, including both quantifiers. The header budget equality therefore holds in the actual two-assumption context of the refutation. The initial-history and escape proofs remain open.
[CertificateRecoverSeed](TimeTravelZF/CertificateRecoverSeed.lean) reduces the initial history to a checked extension with the correct budget. The projection reuses the fresh witness. PRA proves that substitution of variable zero after lifting at cutoff one restores every well-formed body, even under nested quantifiers. Construction of the extension and the escape proof remains open.
[CertificateRecoverEndpoints](TimeTravelZF/CertificateRecoverEndpoints.lean) now discharges the existential elimination in the escape proof. At the last history the arithmetic checker accepts both the saved property and the denial of further extension. The conditional generator theorem Fields.fromRows still needs arithmetic certificates for a first extension and a contradiction at that last history.
[CertificateRecoverStop](TimeTravelZF/CertificateRecoverStop.lean) transports legality from the launch header to the induction budget under both history binders. The last history now rules out a departure at the launch price. The controller must still supply the first departure and prove a contradiction using the saved property and this denial.
[CertificateControllerCases](TimeTravelZF/CertificateControllerCases.lean) permits both controller refutations to use arithmetic induction on histories, as in the source deduction. The checker verifies generalization and elimination of an existential witness even when the branch uses history induction. Fields.fromController is conditional on the launch and return refutations.
[CertificateControllerUse](TimeTravelZF/CertificateControllerUse.lean) opens the saved witness, retains the denial of departure, and extracts the nine conjuncts of the saved record. The 29 interpreted variables support transfer of fixed arithmetic deductions. The proofs depending on the variable controller and its answer list remain open.
[CertificateTransferHistory](TimeTravelZF/CertificateTransferHistory.lean) transfers fixed deductions using the history induction scheme under any populated ambient context and admissible slots. [CertificateTransferCutoff](TimeTravelZF/CertificateTransferCutoff.lean) applies this to the cutoff proof at the opened record for each fixed policy. A policy that varies with the formula code still requires a uniform construction.
[CertificateLaunchBranch](TimeTravelZF/CertificateLaunchBranch.lean) fixes the predecessor in the launch case. The tape before the first command is independent of the policy. Both source hypotheses and legality are available in the launch context. The two controller refutations are still parameters of Fields.checkedGenerator.
[CertificateParameterHistory](TimeTravelZF/CertificateParameterHistory.lean) transfers deductions with a varying ternary program. The source reserves a composition arity. An explicit proof condition forbids using the defining equation of a marked composition. The language programs stay fixed when the arity exceeds their largest composition width. [CertificateParameterIteration](TimeTravelZF/CertificateParameterIteration.lean) checks a recursion with the varying program as its step and rejects unfolding the marker itself. The cutoff proof still needs its safety certificate, and the two controller refutations remain open.
[CertificateParameterBound](TimeTravelZF/CertificateParameterBound.lean) isolates the one remaining safety obligation for the cutoff. PathLaw must convert passage through step i + 1 to legality and proper extension at i. The deduction using history induction to exclude an infinite path now preserves the marker restriction.
[CertificateParameterProcedure](TimeTravelZF/CertificateParameterProcedure.lean) compiles fixed arithmetic proofs at variable policy terms. Only the conclusion of each fixed proof needs an arity bound. Intermediate equations remain unrestricted. The compiled instances support quantifier-free induction.
[CertificatePolicyCutoff](TimeTravelZF/CertificatePolicyCutoff.lean) removes the path hypothesis for variable restart policies. The fixed initial and transition proofs give safety at the root and a legal proper extension at a successful step. Quantifier-free induction propagates safety. The Boolean test compiler reflects each successful guard and recovers every earlier test. History induction then yields a failing test for any checked ternary policy.
[CertificatePolicyBranches](TimeTravelZF/CertificatePolicyBranches.lean) derives the maximal register directly by history induction. At index i the history carries a register whose index is at least i. If no register is maximal, a larger one supplies a successful prefix through the next move. This gives the required legal proper extension. The compiled theorem applies to the frozen controller and opens both the failed test and the maximal register in the same deduction. The initial register and the contradiction under these two witnesses remain inputs.
[CertificatePolicyControl](TimeTravelZF/CertificatePolicyControl.lean) separates the scanner, ticket and reply programs. Each is represented by its own exact code and the compiler forbids unfolding all three placeholders. For launch the first register follows from the opened seed. On return it suffices to produce a register under a failed test. Both branches expose the same two fresh variables, with the final register at zero and the failed test at one. Constructing the seed, handling the return service and discharging the final context remain open.
[CertificatePolicyLaunchRows](TimeTravelZF/CertificatePolicyLaunchRows.lean) constructs the opened seed from the loaded rows, packed site, available record and saved journal. The proof evaluates the initial queue and selector and transports the branch formula through all thirteen fields of the register. The same transport works in reverse when reading a register. The input facts and the final context still need their controller proofs.
[CertificatePolicyFromOrdinary](TimeTravelZF/CertificatePolicyFromOrdinary.lean) now supplies the launch rows from the ordinary branch record and the admitted sites in its log. Its object proofs recover the budget and labels, relocate the source site, transport the saved rows, and combine the packed source and filter tests by prefix induction. The remaining launch inputs are the ordinary branch record and site admission. The return and final refutation are still open.
[CertificatePolicyInputs](TimeTravelZF/CertificatePolicyInputs.lean) isolates five launch premises without requiring the entire ordinary branch. [CertificatePolicyAugment](TimeTravelZF/CertificatePolicyAugment.lean) adds the admission test for each site to the saved journal and proves how to save and recover the two components. Establishing the premises and closing both controller cases remain open.
[CertificateAdmissionFields](TimeTravelZF/CertificateAdmissionFields.lean) constructs the admission program from the guarded legacy gate and the variable formula grade. PRA verifies the symbol and removes the redundant gate guard. The interpretation theorem identifies the augmented journal for each model. Uniform replay under the variable budget and both controller cases remain open.
[CertificateReturnInputs](TimeTravelZF/CertificateReturnInputs.lean) compiles the return queue, grade, two argument memberships and thirteen-field register into a checked initial service state. Five source facts are required, including grade one and site admission. The response to the failed index and both maximality contradictions remain open.
[CertificateServiceRun](TimeTravelZF/CertificateServiceRun.lean) connects the failed index to the first register and then to the maximality argument. The proof compiles the service loop by quantifier-free induction, checks both clock estimates, and uses the failed prefix to stop service. It requires a one-step service rule, a reentry rule, the initial state, and contradictions in the numerical and maximal cases. These premises still need uniform proofs.
[CertificateBudgetAgreement](TimeTravelZF/CertificateBudgetAgreement.lean) and [CertificateSiteAgreement](TimeTravelZF/CertificateSiteAgreement.lean) connect the variable price and admission test to two unary parameters. The compiler blocks both recursion equations for a marked unary program, preserves ordinary unary composition, and verifies the root budget and the site premise inside PRA. The service and register proofs still require generalization from fixed model data to these parameters.
[CertificateControllerFrame](TimeTravelZF/CertificateControllerFrame.lean) gives one width depending only on the inaccessible count. The six fixed components, solvency, and site admission all transfer at that width. The service test checks only the arities of term applications, allowing arbitrary programs inside the gate. Uniform treatment of the archive and the journal, service transitions and the two final contradictions remains open.
[CertificateFrameCargo](TimeTravelZF/CertificateFrameCargo.lean) writes the journal directly in the parameterized language. The checked frame supplies all nine premises to a procedure on 29 slots, and yields the carried record. Its specialization agrees definitionally with the existing model record. Constructing the strengthened journal at extensions and discharging the archive, service, and final contradictions remain open.
[CertificateFramePack](TimeTravelZF/CertificateFramePack.lean) transfers the symbolic journal and admission checks to any packed command. [CertificateVariableRestore](TimeTravelZF/CertificateVariableRestore.lean) recovers the source and the original filter from a checked log, including when the log has grown. The initial service state and transitions still need the symbolic inputs.
[CertificateDynamicStart](TimeTravelZF/CertificateDynamicStart.lean) constructs the initial return state with independent price, admission, send, reply and scan programs. [CertificateDynamicRegister](TimeTravelZF/CertificateDynamicRegister.lean) proves both directions of register conversion. Applying this construction to the archive still requires matching its header and the service transitions.
[CertificateInstallHeader](TimeTravelZF/CertificateInstallHeader.lean) proves that the six archived header fields may be replaced by the header of the symbolic input under every binder. [CertificateArchiveReturn](TimeTravelZF/CertificateArchiveReturn.lean) uses this equality to supply all return inputs except the two dispatch rows. The transition proof remains open.
[CertificateDispatchReturn](TimeTravelZF/CertificateDispatchReturn.lean) obtains both rows from the moving receiver, argument checks and two receiver permission tests. The remaining local obligation is to derive those tests when the ordinary branch is selected.
[CertificateModeStart](TimeTravelZF/CertificateModeStart.lean) derives the initial service state from the guarded selection alone. [CertificateModeAddress](TimeTravelZF/CertificateModeAddress.lean) proves agreement with the original gate at every receiver address for each concrete model. The uniform controller still needs the selection integrated into its arithmetic branch and service transitions.
[CertificateSwitchStart](TimeTravelZF/CertificateSwitchStart.lean) identifies the ordinary controller test with the guarded program at the code level. [CertificateArchivePayment](TimeTravelZF/CertificateArchivePayment.lean) proves credit at the actual receiver. [CertificateLookupAnswer](TimeTravelZF/CertificateLookupAnswer.lean) specializes the answer table subject to well-formedness of the substituted formula.
[CertificateInstanceFormula](TimeTravelZF/CertificateInstanceFormula.lean) proves in PRA that substitution preserves well-formedness for arbitrary formula and expression codes. [CertificateReadAnswer](TimeTravelZF/CertificateReadAnswer.lean) uses this proof to specialize the answer unconditionally. Denial of the initial return state now yields the instantiated answer and the required page credit. The service transitions and use of the arithmetic answer remain open.
[CertificateSessionSegment](TimeTravelZF/CertificateSessionSegment.lean) proves that the loop at a failed index preserves the symbolic state and stops dispatching, given the single-step rule. [CertificateSessionSplit](TimeTravelZF/CertificateSessionSplit.lean) reduces the resulting history deduction to numerical departure or ordinary return with a clock bound. The step and both branches still need proofs.
[CertificateCloseSession](TimeTravelZF/CertificateCloseSession.lean) combines two history inductions for the symbolic policy. It opens a failed check and takes a maximal registered occurrence after ordinary return. [CertificateSessionMeasureRow](TimeTravelZF/CertificateSessionMeasureRow.lean) certifies that the numerical destination extends the restored source tape by exactly the service clock. Both results are conditional on their displayed premises.
[CertificateArchiveReports](TimeTravelZF/CertificateArchiveReports.lean) derives a universally quantified conditional in the opened archive for every numerical stop of the initial service. It recovers the destination row, journal, site checks, tape distance, and the two certificates selected for the same formula. The formula for pair selection now contributes to the slot width. Physical retention and arithmetic truth transfer remain open.
[CertificateSessionRetention](TimeTravelZF/CertificateSessionRetention.lean) and [CertificateSessionCarried](TimeTravelZF/CertificateSessionCarried.lean) recover the full physical invariant from the installed source, checked prefix and actual label equation. [CertificateArchiveCases](TimeTravelZF/CertificateArchiveCases.lean) uses two history inductions to derive the answer and credit conditional on the service step, numerical contradiction, ordinary reentry and maximal occurrence case. These four proofs and the launch case remain open.
[CertificateSessionSynchronize](TimeTravelZF/CertificateSessionSynchronize.lean) verifies that the controller and physical machine compute the same register at each index. [CertificateSessionRouteTrial](TimeTravelZF/CertificateSessionRouteTrial.lean) derives the direct and redirected command equations for ordinary reentry. The transition to a checked branch register remains open.
[CertificateSessionCommands](TimeTravelZF/CertificateSessionCommands.lean) identifies the command and reply on both routes. [CertificateSessionLandLaw](TimeTravelZF/CertificateSessionLandLaw.lean) transfers the travel guard and the resulting log, board, grade and tape equalities to any sufficiently wide parameter slot. Connecting that slot to the controller and recovering the branch register remain open.
[CertificateSessionTravelTrial](TimeTravelZF/CertificateSessionTravelTrial.lean) now carries a failed trial through the next checked prefix and the physical travel update. The peak bound for the landing law remains explicit. Recovering the resumed branch register still requires the queue update.
[CertificateSessionRestoreLabels](TimeTravelZF/CertificateSessionRestoreLabels.lean) proves the router output and preservation of the label tape and its length. [CertificateSessionTripFrame](TimeTravelZF/CertificateSessionTripFrame.lean) discharges all three width bounds on the actual frame. [CertificateSessionOfferTravel](TimeTravelZF/CertificateSessionOfferTravel.lean) supplies the register clock, passed prefix and lower bound under the failed trial binder. The branch data still need to satisfy the occurrence formula.
[CertificateBranchRebuildItems](TimeTravelZF/CertificateBranchRebuildItems.lean) reconstructs the saved context and inserts the returned tree using the actual saved page. [CertificateSessionReloadTrial](TimeTravelZF/CertificateSessionReloadTrial.lean) combines those checks with the restored files at the trial binder. The new item law still needs its width bound on the frame. The local site and packed register remain open.
[CertificateSessionReentryProof](TimeTravelZF/CertificateSessionReentryProof.lean) now proves the register witness under the actual failed trial binder for every slot meeting ReentryRoom. It reads the saved journal at its certified index, recovers the local site and transports all thirteen fields to the packed register. Instantiating the two new bounds on the controller frame remains open.
[CertificateArchiveReentry](TimeTravelZF/CertificateArchiveReentry.lean) proves the width bounds and supplies the complete reentry case to the archive. Only the service step, numerical contradiction and maximal register contradiction remain in this return argument. [CertificateSessionTerminalTrial](TimeTravelZF/CertificateSessionTerminalTrial.lean) reads the last register, proof scanner, journal, failed prefix and trial premise under both binders. The launch argument and full internal reflection checking remain separate obligations.
[CertificateSessionPulseStep](TimeTravelZF/CertificateSessionPulseStep.lean) checks the tag-seven controller transition under explicit width bounds. The paired move extends the passed prefix and gives the new log, board, grade, tape and spending equations. The next register still needs its file and site checks.
[CertificateSessionPulseArchive](TimeTravelZF/CertificateSessionPulseArchive.lean) proves that both new log cells preserve each old lookup. It transports the store, book and page checks, pads the controller labels twice, and retains the journal and sites. The remaining file checks include security, source tape funding and the proof tree.
[CertificateSessionPulseFunding](TimeTravelZF/CertificateSessionPulseFunding.lean) and [CertificateSessionPulseFilter](TimeTravelZF/CertificateSessionPulseFilter.lean) discharge funding and the set filter. Quantifier-free induction propagates the presence of page zero from the checked restart row. The certificate uses two blank source entries and preserves the independent site test.
[CertificateSessionPulse](TimeTravelZF/CertificateSessionPulse.lean) assembles the full tag-seven transition. It transports the saved scans and the proof tree across both draws, preserves the log and shelf, and reassembles the loaded branch under explicit width hypotheses. Descent to a child is a separate obligation.
[CertificateSessionExcludeNarrow](TimeTravelZF/CertificateSessionExcludeNarrow.lean) rules out restriction at a maximal checked register under explicit width bounds. Both parallel lists are reindexed by the same subset. The child retains the scanner proof, and the packed time is exactly the successor of the parent time.
[CertificateSessionWitness](TimeTravelZF/CertificateSessionWitness.lean) and [CertificateSessionUnpack](TimeTravelZF/CertificateSessionUnpack.lean) exclude the two remaining unary rules under explicit bounds. The scanner is still a parameter. Both rules retain the exact child context. Witness introduction extends the live environment with the object read from the selected row and lifts the previous evidence.
[CertificateSessionCutOrders](TimeTravelZF/CertificateSessionCutOrders.lean) recovers both child scanner proofs and verifies the two successive cut commands and final route. The next obligations concern the physical rows, journal extension and right child.
[CertificateSessionCutTrace](TimeTravelZF/CertificateSessionCutTrace.lean) verifies both physical transitions. The first leaves the entry budget for the second. The proof transports the two tapes, page archive, set filter, funding and tree at each intermediate time under explicit bounds. The new journal entry and right child remain to be checked.
[CertificateSessionJournalInsert](TimeTravelZF/CertificateSessionJournalInsert.lean) verifies ordinary insertion for both variable journal tests. Prefix induction preserves each old entry. The scanner check rules out a zero proof address. Cut still requires the specialized source facts and right child.
[CertificateSessionCutSave](TimeTravelZF/CertificateSessionCutSave.lean) derives the left premise bounds at the intermediate board and checks both journals after inserting the exact memo and reference. The physical book extension and right branch remain open.
[CertificateSessionCutBookUpdate](TimeTravelZF/CertificateSessionCutBookUpdate.lean) checks the store, book, page and set tests after saving the left proof. [CertificateSessionCutGuardUpdate](TimeTravelZF/CertificateSessionCutGuardUpdate.lean) also checks the intermediate snapshot, reserve, new proof pointer and extended proof tree. The right site and controller queue still need reconstruction.
[CertificateSessionCutExclude](TimeTravelZF/CertificateSessionCutExclude.lean) completes the cut case under the explicit formula width bounds in RightRoom. The controller saves the left premise, decodes the right queue, and produces a checked register two moves later. Maximality rules this out. Instantiation of the width bounds in the final generator remains open.
[CertificateSessionReadSetKeys](TimeTravelZF/CertificateSessionReadSetKeys.lean) changes the two recursive answers independently at any leaf and derives insertion and collection keys with the level bound for the first object. The insertion bound uses the stored edge. Collection uses the live environment.
[CertificateSessionSiteAgreement](TimeTravelZF/CertificateSessionSiteAgreement.lean) proves that the more explicit test gives the same admission decision on every input word for the intended model. [CertificateSessionSetReceiverLive](TimeTravelZF/CertificateSessionSetReceiverLive.lean) uses it to exclude zero receivers for insertion and collection. The generator still needs to compile the test.
[CertificateSessionServiceWrite](TimeTravelZF/CertificateSessionServiceWrite.lean) checks both dynamic journals on a low service write. [CertificateSessionSiteMiss](TimeTravelZF/CertificateSessionSiteMiss.lean) proves that an admitted row missed by ordinary dispatch has zero address, satisfies both sign guards and occurs in the original journal when the provenance guard holds.
[CertificateSessionSetFirst](TimeTravelZF/CertificateSessionSetFirst.lean) verifies the first physical insertion given the corresponding command. The insertion leaf uses the domain itself. Collection uses the domain at height zero and the predecessor of the height otherwise. Both cases check the debited board and recover the complete successor row.
[CertificateSessionRouteLink](TimeTravelZF/CertificateSessionRouteLink.lean) derives the exact initial link packet from either enabled leaf and the controller queue, preserving the saved register and shelf.
[CertificateSessionLinkStart](TimeTravelZF/CertificateSessionLinkStart.lean) checks the four commands for each set leaf, including the exact call argument extracted at tag 13. It verifies the first physical move without a separate command hypothesis.
[CertificateSessionLinkRoofs](TimeTravelZF/CertificateSessionLinkRoofs.lean) proves legality and the exact row equations for both following pair moves. The insertion consumes one unit of the three guaranteed by the original entry. The first pair leaves enough fuel for the second.
[CertificateSessionPreserveLink](TimeTravelZF/CertificateSessionPreserveLink.lean) carries the grade bound and all ten parameters of the linked data from the original row through insertion and both pair moves.
[CertificateSessionSetReturn](TimeTravelZF/CertificateSessionSetReturn.lean) derives the fourth legal move from the enabled insertion or collection leaf. Shelf membership provides the linked data and two units of credit. The resulting register satisfies the log, board, grade and tape equations for the return.
[CertificateSessionResumeLink](TimeTravelZF/CertificateSessionResumeLink.lean) checks the continuation at the fourth successor. The tag 14 callback reads all four saved registers and the packet flag selects the insertion or collection continuation.
[CertificateSessionPageAudit](TimeTravelZF/CertificateSessionPageAudit.lean) transports the page checks across all four moves. It then checks both insertion entries against their respective intermediate rows and the collection entry against the second row.
[CertificateSessionSavedData](TimeTravelZF/CertificateSessionSavedData.lean) preserves the saved arithmetic checks, the reference to the original caller and its formula through the new journal entries. Given the returned shelf row, it restores arithmetic alignment for the extended context.
[CertificateSessionSetArrivalRows](TimeTravelZF/CertificateSessionSetArrivalRows.lean) transports the selected denial across the physical insertion and two pairs. The return equations then give the branch bounds from the source limits and a live receiver, and recover the context from the stored caller.
[CertificateSessionStoredRows](TimeTravelZF/CertificateSessionStoredRows.lean) discharges the stored caller premise for both leaves. It reconstructs the original context on the final board and verifies the formula match for the new proof.
[CertificateSessionSetSite](TimeTravelZF/CertificateSessionSetSite.lean) reads the source deduction from the original journal. Under the screened admission rule it proves both resumed sites with the original scanner and fuel.
[CertificateSessionSetThaw](TimeTravelZF/CertificateSessionSetThaw.lean) proves the seven-page clock equation, extends the label and shelf checks, and restores the saved tail of the proof context for insertion and collection.
[CertificateSessionSetPrices](TimeTravelZF/CertificateSessionSetPrices.lean) recovers both insertion endpoints and proves the budget bounds for insertion and collection. The live receiver supplies the original budget through the saved caller record.
[CertificateSessionInsertDelivery](TimeTravelZF/CertificateSessionInsertDelivery.lean) transports both insertion witnesses, verifies the interval between the copied endpoints and checks the returned proof tree and its labels under the screened controller.
[CertificateSessionCollectionDelivery](TimeTravelZF/CertificateSessionCollectionDelivery.lean) verifies the collection witness at the second pair, its copied proof and the direct return code with seven padded labels.
[CertificateSessionReturnHeads](TimeTravelZF/CertificateSessionReturnHeads.lean) rebuilds the proof head in the saved caller frame in both cases, extends physical and label alignment, and restores arithmetic checks.
[CertificateSessionCollectGuard](TimeTravelZF/CertificateSessionCollectGuard.lean) verifies both packet checks on each direct set answer. Insertion preserves the marked pair and collection derives its reserved page from the original level bound and entry credit.
[CertificateSessionScannedRows](TimeTravelZF/CertificateSessionScannedRows.lean) preserves the stored checks through seven new pages, restores the saved caller and constructs the complete ArithmeticSeed.rows proof for each set reply.
[CertificateSessionSetPayment](TimeTravelZF/CertificateSessionSetPayment.lean) preserves the reserve and both tape checks through the seven new pages. The mode four service obtains its credit from the entry budget and the first pair expenditure.
[CertificateSessionCollectLog](TimeTravelZF/CertificateSessionCollectLog.lean) registers both insertion services and the collection service. Each append preserves the checked journal, screened site condition and set filter at the returned board.
[CertificateSessionExcludeSets](TimeTravelZF/CertificateSessionExcludeSets.lean) verifies the label tape and queue on the four moves, reconstructs the full resumed branch, and excludes both set rules at a maximal register under the width and admission hypotheses.
[CertificateSessionCapacity](TimeTravelZF/CertificateSessionCapacity.lean) derives a sufficient arity from the proof requirements of the session and installs it in the guarded frame. [CertificateSessionDisabledTrial](TimeTravelZF/CertificateSessionDisabledTrial.lean) transfers the exclusion of all six direct rules at the maximal register into the history proof under the screened admission hypothesis.
[CertificateScreenJournal](TimeTravelZF/CertificateScreenJournal.lean) compiles screened admission and gives the initial journal check and direct exclusions for a controller with explicit tests. The transition proof for the catalogue remains open.
[CertificateSessionContractTrial](TimeTravelZF/CertificateSessionContractTrial.lean) accepts a checked transition proof inside the trial context. It uses that premise in the successor steps of both quantifier-free inductions and combines the resulting response with reentry and the maximal register argument. The generator must still produce the transition proof and discharge the numerical and maximal cases.
[CertificateScreenCases](TimeTravelZF/CertificateScreenCases.lean) derives the negation of dispatch in the screened journal from those three checked rows. Preparation, cargo, admission, reentry, width and frame validity are supplied internally.
[CertificateScreenAnswer](TimeTravelZF/CertificateScreenAnswer.lean) derives the arithmetic answer and receiver credit from the same three rows. The controller and the archive use the same catalogue test. The compiled inspection at the archive marker agrees with the explicit controller test.
[CertificateSessionResultAccess](TimeTravelZF/CertificateSessionResultAccess.lean) recovers the numerical address in the original archive and the failure of ordinary inspection. The proof reads the admission and provenance tests at the same index. [CertificateArchiveUnder](TimeTravelZF/CertificateArchiveUnder.lean) extracts the shifted archive and credit rows under the trial binder.
[CertificateExitAnswer](TimeTravelZF/CertificateExitAnswer.lean) specializes both rows to the computed return address. The answer body shifts at depth one, leaving its own argument bound. The resulting answer and credit are checked in the numerical exit context without assuming any of the three controller cases.
[CertificateExitRestore](TimeTravelZF/CertificateExitRestore.lean) proves the universal answer and credit assertions for the whole destination log. For any entry that fails ordinary inspection, a checked slot search and the two journal scans recover its membership in the original log.
[CertificateRouteMerge](TimeTravelZF/CertificateRouteMerge.lean) checks the empty and successor proofs for refuting a list of answers. The successor combines two proofs in the same context, after either direct instantiation or instantiation under the trial binder.
[CertificateRouteInduction](TimeTravelZF/CertificateRouteInduction.lean) verifies the recursive proof assembler by quantifier-free list induction in PRA. [CertificateRoutePosition](TimeTravelZF/CertificateRoutePosition.lean) checks the index of each occurrence against the fixed seed, including repeated bodies. [CertificateRouteArchive](TimeTravelZF/CertificateRouteArchive.lean) combines the assembled refutation with the archive answer given verified branches. The concrete branch certificates remain open.
[CertificateRouteSigns](TimeTravelZF/CertificateRouteSigns.lean) automatically discharges every positive entry and reduces each pair to a single negative service at its successor index. [CertificateRouteExit](TimeTravelZF/CertificateRouteExit.lean) applies the compiled test to the numerical exit in the actual controller context. Proving acceptance for a concrete service program remains open.
[CertificateRouteDetect](TimeTravelZF/CertificateRouteDetect.lean) verifies a primitive recursive failure search in PRA. A rejected list supplies an explicit negative entry, its exact suffix, and a failed service check at ten plus its offset. This reduction applies even before formula validity is used. Recovering the subformula occurrence and constructing the service remain open.
[CertificateRouteEnumeration](TimeTravelZF/CertificateRouteEnumeration.lean) proves the four enumeration equations in PRA. [CertificateRouteSegment](TimeTravelZF/CertificateRouteSegment.lean) locates entire subtables in the source at the root, unary child and both binary children. A failed negative sign rules out the first cell and identifies the exact body at the second cell. The traversal to that cell remains open.
[CertificateRouteArrival](TimeTravelZF/CertificateRouteArrival.lean) now verifies the traversal by quantifier-free induction. In at most j+1 iterations a negative cell at j yields the complete subtable starting at j−1, with the width increased under existential binders. [CertificateRouteService](TimeTravelZF/CertificateRouteService.lean) reduces the numerical exit to checking the service for this specific occurrence, with key 10+j. The concrete service program is still required.
[CertificateRouteSchema](TimeTravelZF/CertificateRouteSchema.lean) generates the branch program from a checked history proof with two packed parameters. The proof is constructed independently of the failure search. [CertificateRouteApply](TimeTravelZF/CertificateRouteApply.lean) applies this compiler to the numerical exit and screened answer. The local history proof and the screened cases are still required.
[CertificateRouteEvidence](TimeTravelZF/CertificateRouteEvidence.lean) opens the two witnesses of the actual claim in each controller context. The five checked projections give the selected key, compatibility, agreement, matching and denial. The remaining local proof must refute these data using the controller.
[CertificateRouteAddresses](TimeTravelZF/CertificateRouteAddresses.lean) verifies the packed controller interpretations for both branches. [CertificateRouteProcedures](TimeTravelZF/CertificateRouteProcedures.lean) transfers checked arithmetic and induction rows to the two-witness context. The slot proof treats marked compositions and unary recursion separately.
[CertificateSessionReturnProper](TimeTravelZF/CertificateSessionReturnProper.lean) transfers the two-move proper-extension proof to a checked history row. It accepts the previous distance or derives it from the numerical session and the destination tape identity.
[CertificateRouteSupply](TimeTravelZF/CertificateRouteSupply.lean) compiles a negated answer under extra hypotheses and discharges them before applying the existing history proofs in their original context. [CertificateRouteUseFiles](TimeTravelZF/CertificateRouteUseFiles.lean) recovers payment, solvency and archive under the two witnesses and the screened payment on direct return.
[CertificateRouteCharge](TimeTravelZF/CertificateRouteCharge.lean) transfers the saved credit to the required price of the selected formula. [CertificateRouteScreenPrice](TimeTravelZF/CertificateRouteScreenPrice.lean) and [CertificateRouteExitPrice](TimeTravelZF/CertificateRouteExitPrice.lean) instantiate this procedure in both service contexts.
[CertificateRouteTravelLaw](TimeTravelZF/CertificateRouteTravelLaw.lean) supplies a checked travel procedure with variable key offset and price. It derives arrival, cleared pin, positive width and fuel from readiness, the grade floor, destination, key and payment.
[CertificateRouteFinish](TimeTravelZF/CertificateRouteFinish.lean) preserves the exact equation relating the key to the recovered occurrence. This excludes spurious keys below 11 in the service context.
[CertificateRouteNumerals](TimeTravelZF/CertificateRouteNumerals.lean) proves by quantifier-free induction that shifting and substitution preserve the code of every numeral. [CertificateRouteKeyLarge](TimeTravelZF/CertificateRouteKeyLarge.lean) decodes the actual selector under both witnesses and obtains a double successor at the selected address.
[CertificateRouteTrip](TimeTravelZF/CertificateRouteTrip.lean) applies the checked travel rule to that selector and the recovered payment. [CertificateRouteTripSlots](TimeTravelZF/CertificateRouteTripSlots.lean) fills the last three slots from the selected occurrence, preserving the receiver address. The controller must still supply the source row and destination proof.
[CertificateRouteTripFrame](TimeTravelZF/CertificateRouteTripFrame.lean) proves that the three new bindings preserve all source data. [CertificateRouteTripScreen](TimeTravelZF/CertificateRouteTripScreen.lean) recovers those data from the direct controller frame using grade equality and the moving record.
[CertificateRouteDirectArrival](TimeTravelZF/CertificateRouteDirectArrival.lean) applies travel to the screened controller using its actual three frame projections and credit. The resulting certificate includes arrival, a cleared pin, positive width and adequate fuel. Its hypotheses include the screened contract cases.
[CertificateRouteNumericalArrival](TimeTravelZF/CertificateRouteNumericalArrival.lean) obtains the same travel certificate at a numerical return from the actual session certificate, with its own row, tape and receiver. [CertificateRouteUseTrip](TimeTravelZF/CertificateRouteUseTrip.lean) discharges the supplied files in either branch given a local contradiction after arrival.
[CertificateRouteCargoLaw](TimeTravelZF/CertificateRouteCargoLaw.lean) checks the transfer of physical records, stored entries, vault and funding through travel and two draws. The journal is passed separately, so the arity bound is independent of the source fuel and scanner. [CertificateRouteCargoScreen](TimeTravelZF/CertificateRouteCargoScreen.lean) specializes the procedure to the controller frame.
[CertificateRouteCargoScreened](TimeTravelZF/CertificateRouteCargoScreened.lean) and [CertificateRouteCargoNumerical](TimeTravelZF/CertificateRouteCargoNumerical.lean) deliver the transferred records and the arrival proof in the same context under both witnesses. The numerical case uses its own session tape and journal. [CertificateRouteCargoWidth](TimeTravelZF/CertificateRouteCargoWidth.lean) gives a single sufficient arity for both transfers.
[CertificateRouteIssueBranches](TimeTravelZF/CertificateRouteIssueBranches.lean) derives the next ready row, legal tape, proper extension, allocated pair and remaining fuel in both branches. The bound is the grade of the encoded selected formula. Further use requires a connection to the source truth and answer certificates.
[CertificateRouteCopyLaw](TimeTravelZF/CertificateRouteCopyLaw.lean) transports the archived argument tree across the debit and both draws. [CertificateRouteCopyTrial](TimeTravelZF/CertificateRouteCopyTrial.lean) and [CertificateRouteCopyScreen](TimeTravelZF/CertificateRouteCopyScreen.lean) supply the resulting archive, depth check and link to the original receiver alongside funding and the saved records.
[CertificateQuoteFormCheck](TimeTravelZF/CertificateQuoteFormCheck.lean) proves in PRA that every valid variable formula code generates a valid binary quotation symbol. The checked generator therefore selects the raw symbol. The scan equations cover every constructor, including existential bodies at unchanged quotation depth.
[CertificateQuoteRun](TimeTravelZF/CertificateQuoteRun.lean) checks the inner composition equation on variable binary programs. [CertificateQuoteConstructors](TimeTravelZF/CertificateQuoteConstructors.lean), [CertificateQuoteArithmetic](TimeTravelZF/CertificateQuoteArithmetic.lean) and [CertificateQuoteZero](TimeTravelZF/CertificateQuoteZero.lean) emit proof rows for all constructors. Variable indices still use the literal program applied to two zeros.
[CertificateQuoteLiteralCorrect](TimeTravelZF/CertificateQuoteLiteralCorrect.lean) converts that application into the numeral of the variable index. A primitive recursive generator emits equation and replacement rows. Quantifier-free induction proves that the checker accepts the output for every index in every valid environment.
[CertificatePathStable](TimeTravelZF/CertificatePathStable.lean) verifies projection of arbitrary tuple entries under shift and substitution. The generated inner proofs read the new value at index zero and recover each old entry at its successor.
[CertificatePathReverse](TimeTravelZF/CertificatePathReverse.lean) checks both directions of equality between reading a variable from the packed tuple and instantiating its projected syntax first with the old tuple under one binder and then with the new witness. The proof code branches on the actual index.
[CertificatePathFusion](TimeTravelZF/CertificatePathFusion.lean) proves by quantifier-free induction that raising through any number of binders adds the depth to variable indices and distributes over applications, vectors and packed pairs.
[CertificatePathActionSlots](TimeTravelZF/CertificatePathActionSlots.lean) gives admissible slots at any depth from arbitrary valid expressions. A simultaneous quantifier-free induction on the original term and argument vector codes proves both shift stability and cancellation of one raise by substitution, for every cutoff at most the depth.
[CertificatePathNestedRead](TimeTravelZF/CertificatePathNestedRead.lean) emits checked equality rows in both directions at arbitrary depth and variable index. Variables below the depth stay bound, the index at the depth reads the witness, and larger indices read the corresponding entries in the saved tuple.
[CertificatePathGenerator](TimeTravelZF/CertificatePathGenerator.lean) compiles the two directions into six-input primitive recursive programs and proves the checker equations in PRA. The context input only has to pass the environment test. Quantifier-free list induction derives validity under repeated lifting.
[CertificatePathTermCases](TimeTravelZF/CertificatePathTermCases.lean) verifies both expression endpoints and assembles equality proofs for zero, variables, successor and binary arithmetic operations from the corresponding child proofs.
[CertificatePathTermScan](TimeTravelZF/CertificatePathTermScan.lean) defines a single primitive recursive traversal for each direction. Its equations call the checked successor and binary programs with proof codes fetched at the child addresses.
[CertificatePathScanCorrect](TimeTravelZF/CertificatePathScanCorrect.lean) proves in object-level PRA that for every well-scoped arithmetic term, both directions of the traversal emit a checked equality proof and both endpoints are valid expressions. The induction uses the original term code and allows arbitrary depth, ambient context and witness and tuple expressions.
[CertificatePathFormulaInvariant](TimeTravelZF/CertificatePathFormulaInvariant.lean) establishes the implication generator for every well-scoped equality and strict inequality. The two endpoint formulas are well formed independently of context validity, so their use in a larger context can be justified before invoking the proof checker there.
[CertificatePathLogicalSteps](TimeTravelZF/CertificatePathLogicalSteps.lean) verifies the implication proof codes at negation, conjunction and existential quantification from child certificates in the exact enlarged contexts. Negation reverses the direction. Existential introduction uses the same fresh witness after shifting the target.
[CertificateFoldEngine](TimeTravelZF/CertificateFoldEngine.lean) reuses the path induction and fold of checkpoint 180. A local proof can request the checked output of either child once its measure decreases. The whole frame may grow, including its proof context. The exported theorem verifies the root checker in PRA under this local obligation.
[CertificateFoldTruth](TimeTravelZF/CertificateFoldTruth.lean) discharges that obligation for arbitrary well-scoped arithmetic formula codes. It verifies the two primitive recursive implication generators between instantiating an existential body at a witness and evaluating its truth formula on the tuple extended by that witness. The forward and reverse deductions work in every valid proof context.
[CertificateWitnessOpen](TimeTravelZF/CertificateWitnessOpen.lean) proves that opening a shifted tuple at the fresh variable recovers the original binder body, including below nested binders. It produces a checked truth row on the extended tuple directly from the premise of existential elimination.
[CertificateDenialSite](TimeTravelZF/CertificateDenialSite.lean) extracts the exact denial and slot equations from both forms of the controller claim. [CertificateMatchingChecked](TimeTravelZF/CertificateMatchingChecked.lean) checks a primitive recursive proof builder that extends all equations when a witness is packed. The zero-arity case starts with the new witness. [CertificateDenialBranches](TimeTravelZF/CertificateDenialBranches.lean) discharges the two conjunction branches in history logic. The atomic comparison, archive transitions and recursive controller still need to be connected.
[CertificateOperandComparison](TimeTravelZF/CertificateOperandComparison.lean) checks a single primitive recursive traversal translating every scoped arithmetic operand from frame evaluation to tuple projections. [CertificateOperandFacts](TimeTravelZF/CertificateOperandFacts.lean) derives both directions for equality and strict inequality. The archive uses a separate closing operation on codes. Its relation to frame evaluation still needs proof.
[CertificateClosureEvidence](TimeTravelZF/CertificateClosureEvidence.lean) closes this comparison. The same operand scan checks that depth-zero closing produces a literal with the evaluated value. Both atomic relations now transfer in both directions, and a linked archive fact contradicts the selected denial. Extracting these facts from the archived tree and assembling the recursion remain open.
[CertificateArchiveAddress](TimeTravelZF/CertificateArchiveAddress.lean) now reads the fact from the tree stamp and deep check and obtains agreement from the actual service address. Both atomic denials yield a history contradiction given the stamped, deeply checked tree. Obtaining this tree from the controller records and threading it through recursion remain open.
[CertificateArchiveCallback](TimeTravelZF/CertificateArchiveCallback.lean) completes the local rules for an arbitrary coded arithmetic formula and a supplied archive record. The conjunction yields both child records, the existential extends both frames by the saved witness, and negation produces the callback destination and positive truth. Recursive dispatch and the positive reply remain open.
[CertificateArchiveDispatch](TimeTravelZF/CertificateArchiveDispatch.lean) passes the child record, slot equations and denial into each conjunct and discharges those premises in reverse order. The existential branch uses the identical saved number for the archive and the arithmetic tuple. The recursive generator and the positive continuation remain open.
[CertificateArchiveTrial](TimeTravelZF/CertificateArchiveTrial.lean) and [CertificateArchiveScreen](TimeTravelZF/CertificateArchiveScreen.lean) obtain the initial arithmetic state from the forwarded copy at both service sites. The copied frame can differ from the receiving frame. The comparison composes through the actual address, including the trial substitution. Both constructions retain the funded pair and carried records for use by the continuation.
[CertificateReplyIssue](TimeTravelZF/CertificateReplyIssue.lean) proves the positive tree construction rules for variable keys and formulas. The arithmetic extension predicate asserts size growth and preservation of each old slot. Each output tree works in every such extension. At conjunction the left tree can therefore be used after the right computation enlarges the log. The shelf update, funding, and compilation of these deductions into the recursive checker remain open.
[CertificateReplyAllowance](TimeTravelZF/CertificateReplyAllowance.lean) now checks the variable-key shelf update and the composition of positive replies. Issuing a denial writes the log and appends one empty auxiliary shelf. Payment uses the actual saved page and a separate bound on the global budget. Supplying the initial budget, preserving the arithmetic claims, and compiling recursive dispatch remain open.
[CertificateRouteCostPosition](TimeTravelZF/CertificateRouteCostPosition.lean) proves in PRA that every valid formula at a catalogue position has negation depth bounded by that of the source. This uses induction on the actual route, including both branches of a conjunction. Relating depth to the runtime denial rank remains open.
[CertificateRouteCostFunding](TimeTravelZF/CertificateRouteCostFunding.lean) identifies the actual allowance program at a permitted site with the numeral program for the local depth plus two and the unused depth. The zero and successor equations let a certificate consume the unused depth by induction.
[CertificateNumeralPayment](TimeTravelZF/CertificateNumeralPayment.lean) constructs a checked proof that the allowance applied to any well-formed argument covers the numeral for the local depth plus two. Two primitive recursive proof generators handle evaluation and numeral comparison. Both compile their base and step deductions with Row.runAt. The runtime rank comparison still needs the formula constructors.
[CertificateRankAtoms](TimeTravelZF/CertificateRankAtoms.lean) and [CertificateRankConnectives](TimeTravelZF/CertificateRankConnectives.lean) now give checked rank bounds for both atomic forms and all three logical constructors. The conjunction step widens both children to the same bound before applying the maximum rule. Assembling the constructor rows into one recursive certificate is pending.
[CertificateRankCharge](TimeTravelZF/CertificateRankCharge.lean) completes this assembly. A primitive recursive scan generates checked rank certificates for formulas of arbitrary depth. At any permitted reply, charge constructs a checked deduction that the actual allowance applied to any well-formed argument covers the runtime rank plus two. Updating the arithmetic journal and compiling recursive dispatch remain open.
[CertificateAdmissionDescendant](TimeTravelZF/CertificateAdmissionDescendant.lean) verifies the admission test for an issued row at a descendant position, given the page payment and the two sign checks. The compiler interprets separate unary markers for the old test and the allowance. Its code agreement covers the whole gate, including the fallback branch. The key bound for the test is independent of the exact key needed by the arithmetic journal.
[CertificateSignAdmission](TimeTravelZF/CertificateSignAdmission.lean) discharges both sign checks by a checked formula scan. At a negation the proof uses the sign of its child through the stored shape. The remaining payment premise is the lower bound on page fuel.
[CertificatePageIssue](TimeTravelZF/CertificatePageIssue.lean) now transports page coverage through conjunction and number binding and spends it at negation. Given the parent position and coverage, issue fills the source and position fields itself. It returns checked deductions of admission, source equality and exact key equality for the same record. Initial coverage and preservation of journal claims remain to be supplied.
[CertificatePageResources](TimeTravelZF/CertificatePageResources.lean) derives coverage from the active trip. The denial branches retain the controller premise, source position and payment through conjunction, number binding and reindexing. Negation returns the destination and positive truth with both the reserve and child coverage. The positive reply and journal update remain open.
[CertificateCleanIssue](TimeTravelZF/CertificateCleanIssue.lean) proves both object comparisons for an arbitrary scoped numerical formula under the receiver and current object assignments. A single recursive certificate handles all five constructors and prepare pairs it with admission at the same position. Journal preservation and positive reply assembly remain open.
[CertificatePositiveBinder](TimeTravelZF/CertificatePositiveBinder.lean) carries the checked truth, frame correspondence and page coverage into the fresh number context and discharges the branch in history induction. Positive conjunction projects both children. A nested negative position supplies admission and both object comparisons. Global budget projection, journal updates and reply assembly remain open.
[CertificateCeilingSave](TimeTravelZF/CertificateCeilingSave.lean) projects the global budget through three checked additions and the root header. HeaderBound.direct uses the actual screen slots and HeaderBound.shift preserves alignment under number binding. The nested negative case now supplies the global bound together with the checked admission and object comparisons. Trial header alignment, journal updates and reply assembly remain open.
[CertificateCeilingActive](TimeTravelZF/CertificateCeilingActive.lean) identifies the actual header slot on both forwarded paths, including the relocated trial price channel. The reply account supplies both budget bounds and the admission and comparison certificates at a nested negative, including after lifting or a change of log and receiver. Journal updates and reply assembly remain open.
[CertificateJournalSaved](TimeTravelZF/CertificateJournalSaved.lean) checks the numerical reply for a nested negation, including the symbolic source journal, page solvency, cargo, extension of the log and validity of the output. The new log appends exactly the admitted record. The theorem requires prior stock, pair readiness, a live environment and sufficient slot capacity. Propagation of arithmetic site claims and recursive assembly remain open.
[CertificateJournalService](TimeTravelZF/CertificateJournalService.lean) extends the screened site list for the same appended record. The procedure selects the numerical gate using the proved late key and source signs, and the relocated service uses its actual admission marker. A single port width covers both this extension and the controller delivery and copying requirements. The dynamic answer lookup and recursive reply assembly remain open.
[CertificateJournalAnswer](TimeTravelZF/CertificateJournalAnswer.lean) introduces the dynamic answer at the precise negative child of the saved occurrence. A primitive recursive program constructs checked implications from each nonempty suffix to the whole catalogue by quantifier-free induction. The offset calculation and the actual key field identify the chosen alternative. The claim at the saved entry, its propagation through the log and recursive reply assembly remain open.
[CertificateJournalClaim](TimeTravelZF/CertificateJournalClaim.lean) constructs the claim and the answer at the new record. The two witnesses are the original frame and the arithmetic tuple. The stored receiver has the same numerical bindings, so the two evaluations agree. The challenge supplies the denial and the matching checks at the exact arity of the child. Propagation through the log and recursive reply assembly remain open.
[CertificateExchangeInstance](TimeTravelZF/CertificateExchangeInstance.lean) proves that moving an instantiated formula under a fresh binder is equivalent to moving its body and argument separately. The argument must be a well-formed expression. Quantifier-free induction covers variables, applications, argument lists and every formula constructor. The whole-log rule and recursive reply assembly remain open.
[CertificateJournalIntact](TimeTravelZF/CertificateJournalIntact.lean) proves whole-log preservation for a numerical reply in both arithmetic and history proof contexts. At a fresh variable, old membership reopens the previous universal statement. Otherwise membership in the extended list gives equality to the appended record, and checked substitution transports its answer. The two log positions must be the actual old and extended logs. Recursive reply assembly and the final reflection generator remain open.
[CertificateReplyComparison](TimeTravelZF/CertificateReplyComparison.lean) constructs checked physical replies for positive equality and strict inequality from tuple matching and the asserted arithmetic comparison. The static rules also combine two physical replies across a log extension and enclose a numerical witness. Packaging these rules as recursive certificates and the full reflection generator remain open.
[CertificateReplyGrowth](TimeTravelZF/CertificateReplyGrowth.lean) gives the common checked output formula for comparisons, nested negations, conjunctions and number witnesses. Slot alignment transports checked deductions under binders. Conjunction uses the actual intervening log extension. The witness rule requires a child at the extended frame. Recursive calls, discharge of their output witnesses and the full reflection generator remain open.
[CertificateBundleCarry](TimeTravelZF/CertificateBundleCarry.lean) checks a continuation with four fresh numbers for the log, shelf, value and tree. The universal continuation can be instantiated at concrete expressions or proved by discharging a contradiction under the four binders. The construction includes the shift of the carried premise. The controller instance, recursive calls and full reflection generator remain open.
[CertificateBundleServe](TimeTravelZF/CertificateBundleServe.lean) instantiates the continuation with log growth, inventory, screened sites, the answer log and the physical output. The child can have different inputs from the parent. The compiler still needs the recursive cases and the full reflection generator.
[CertificateBundlePair](TimeTravelZF/CertificateBundlePair.lean) closes the comparison branches and checks how to pass a completed witness or pair to the parent. For a pair the second child starts at the first log, and the two growth proofs compose. Producing the child calls, the negative branch and the uniform reflection generator remain open.
[CertificateBundleControl](TimeTravelZF/CertificateBundleControl.lean) checks the negative branch from the positive assertion, account and control premise. The same saved record gives the extended log, new shelf, inventory, screened sites, answer log and physical output. Producing recursive calls and the uniform reflection generator remains open.
[CertificateBundleRunning](TimeTravelZF/CertificateBundleRunning.lean) verifies entry into the number binder and return from the recursive premise. The child uses an extended frame and retains object liveness. Its four fresh outputs are discharged to the original continuation. Conjunction calls and the uniform reflection generator remain open.
[CertificateBundlePairStep](TimeTravelZF/CertificateBundlePairStep.lean) verifies both child calls for conjunction. The right premise receives the actual log and shelf of the left premise. Its continuation recovers the first output under four further binders and returns the combined proof. Uniform compilation, launch and the full reflection generator remain open.
[CertificatePackedChild](TimeTravelZF/CertificatePackedChild.lean) reduces uniform proof recursion to a two-variable checked step. The first variable preserves the root. The second stores the request and both child proofs. Child certificates can be read only with a checked decrease and guard. Instantiating the step, launch and the full reflection generator remain open.
[CertificatePackedUnpack](TimeTravelZF/CertificatePackedUnpack.lean) checks the 23 request fields and the generated history context. Recursive proofs now work in arbitrary two-variable contexts with explicit root admissibility. A verified step can be applied to actual controller premises. Computing the branch program, verifying the step, launch and the uniform reflection generator remain open.
[CertificatePackedBranches](TimeTravelZF/CertificatePackedBranches.lean) computes child requests by a primitive recursive branch program. Both calls of a conjunction and the call under a number binder use checked strict decreases and reproduce the exact contexts of their parent proofs. Assembling the step for arbitrary formula tags, launch and the full reflection generator remain open.
[CertificatePackedStep](TimeTravelZF/CertificatePackedStep.lean) derives the local step uniformly on formula codes given the slot, guard and gate checks in `Blueprint.Support`. The compiler selects checked deductions by primitive recursive tests. Instantiating those checks, launch and the full reflection generator remain open.
[CertificatePackedRespond](TimeTravelZF/CertificatePackedRespond.lean) supplies the actual service slot, gate and archive test. The checked recursion now accepts a positive formula with its continuation, inventory, sites, answer book, readiness and activity deductions. Connecting these inputs to the enclosing controller, launch and the full reflection generator remain open.
[CertificatePageRequests](TimeTravelZF/CertificatePageRequests.lean) recovers the five archive premises from their extended context. The binder case uses the archived witness and discharges the child premises. The comparison of distinct compatible formulas, enclosing controller, launch and the full reflection generator remain open.
[CertificateMixedCaller](TimeTravelZF/CertificateMixedCaller.lean) proves a checked comparison for every compatible caller by universally quantifying its code inside the arithmetic certificate. The archived pointer is preserved on the change of target. Combining this destination with the new reply, the enclosing controller, launch and the full reflection generator remain open.
[CertificateMixedAnswer](TimeTravelZF/CertificateMixedAnswer.lean) transports the original caller through log growth and joins it to the new archive. A denied negation with the five service deductions reduces to a continuation on the resulting moving state. Deriving those service deductions during archive descent, closing the continuation, launch and the full reflection generator remain open.
[CertificateMixedStored](TimeTravelZF/CertificateMixedStored.lean) reconstructs the five service deductions from a single store. The store survives opening the archived numerical witness. The archive recursion, closing the continuation, launch and the full reflection generator remain open.
[CertificateArchiveDispatchCases](TimeTravelZF/CertificateArchiveDispatchCases.lean) checks 27-field archive requests and the two atomic cases, conjunction and archived witness. A fixed continuation survives the witness update. Constructing that continuation, compiling the archive recursion, launch and the full reflection generator remain open.
[CertificateArchiveDenied](TimeTravelZF/CertificateArchiveDenied.lean) closes a denied negation through the positive interpreter using a fixed eight-argument continuation. The archive context assumes that continuation. Deriving it from maximality, compiling archive recursion, launch and the full reflection generator remain open.
[CertificateArchiveResume](TimeTravelZF/CertificateArchiveResume.lean) compiles the five archive cases into a recursive procedure and discharges the local assumptions. Its caller supplies a funded record and the exclusion certificate. Deriving exclusion from maximality, launch and the full reflection generator remain open.
[CertificatePayloadInduction](TimeTravelZF/CertificatePayloadInduction.lean) packs twenty fields into one witness and constructs a proper legal extension for any marked 29-slot formula given the destination facts. Connecting this formula to the controller property, proving those facts, launch and the full reflection generator remain open.
[CertificateFamilyController](TimeTravelZF/CertificateFamilyController.lean) handles variable archive syntax with a family of formulas. Object-level substitution transports the archive across the log projection. The family extension rule uses a single packed witness for all fields. The controller still needs the concrete journal, credit, destination facts and agreement with maximality, followed by launch and the reflection generator.
[CertificateScreenExcludeComponents](TimeTravelZF/CertificateScreenExcludeComponents.lean) proves the screened controller contradiction given a proper legal destination with all nine components. Lean checks the journal guards, credit, archive, and shift past the old tape against the original maximality formula. Producing these premises from the returned move, launch and the uniform reflection generator remain open.
[CertificateDestinationFinish](TimeTravelZF/CertificateDestinationFinish.lean) obtains six destination components from the return data and packs the shared witness. The fresh shelf is return slot 2. The remaining inputs are header agreement, readiness, grade, physical validity, properness and legality. The archive accepts exclusion obtained by history induction. Connecting the two routes to these proofs, launch and the reflection generator remain open.
[CertificateDestinationClose](TimeTravelZF/CertificateDestinationClose.lean) constructs the eight-argument exclusion under the controller premises and discharges it through the recursive archive. Both routes still need to provide the fixed physical facts, legality and properness, the denial, and a funded archive entry. Launch and the reflection generator remain open.
[CertificateDestinationIssued](TimeTravelZF/CertificateDestinationIssued.lean) now takes readiness, grade and legality from the issued row and matches the archive arguments to the destination. The direct edge follows from source agreement. Remaining work includes the trial edge, physical and header facts, the denial and record, launch and uniform reflection.
[CertificateDestinationTransition](TimeTravelZF/CertificateDestinationTransition.lean) derives the proper extension for the numerical route using the departure and the subsequent return. Only transit fields 16 and 22 determine the final tape. Wiring these fields, physical validity, header alignment, the denial and funded record, launch and uniform reflection remain open.
[CertificateDestinationRoutes](TimeTravelZF/CertificateDestinationRoutes.lean) now proves both implications for the patched transit slots, including the trial extension from the original history. Application still requires the physical row, denial, original inputs and numerical trial facts, and the funded record. Launch and uniform reflection remain open.
[CertificateDestinationTrialCase](TimeTravelZF/CertificateDestinationTrialCase.lean) derives the physical row on both routes. It uses the old cargo and movement on the direct route, and the numerical certificate on the trial route. The actual service data, denial, funded record, launch and uniform reflection still need to be connected.
[Direct](TimeTravelZF/CertificateRelocateScreenFinish.lean) and [trial](TimeTravelZF/CertificateRelocateExitFinish.lean) premises now use the actual service contexts. The controller certificate already contains the distance from the original tape, so the trial route can use it directly. The funded archive record, final application to the routes, launch and uniform reflection remain open.
[Both routes](TimeTravelZF/CertificateRecordRoutes.lean) recover the saved copy in their controller contexts. [The archive proof](TimeTravelZF/CertificateRecordClose.lean) identifies the six fields of the saved world and accepts a separate history proof of the store. The store derivation, route applications, launch and uniform reflection remain open.
The initial claim allows arbitrary unused object bindings. [Resetting the receiver](TimeTravelZF/CertificateResetArchive.lean) preserves the archive agreement and [rebuilds every numerical match](TimeTravelZF/CertificateResetChecked.lean). The positive key now suffices for [liveness](TimeTravelZF/CertificateResetLive.lean). The remaining inputs to [the controller proof](TimeTravelZF/CertificateStoreApply.lean) include inventory, screening and the ledger. The launch and uniform reflection remain open.
[The inventory proof](TimeTravelZF/CertificateInventoryIssue.lean) identifies the post-copy fields and combines them with solvency. [Direct](TimeTravelZF/CertificateInventoryScreenResult.lean) and [trial](TimeTravelZF/CertificateInventoryTrialResult.lean) closure now require the four records in their local contexts. [Ledger transport](TimeTravelZF/CertificateInventoryBook.lean) preserves the bound guard and answer. Supplying the records, launch and reflection remain open.
[The numerical exit](TimeTravelZF/CertificateLedgerScreened.lean) now yields a checked contradiction in its actual history context. Both routes recover the four records and discharge every extra supply. The direct case still depends on the service transition and the last occurrence after the six direct exclusions. Launch and uniform reflection remain open.
[CertificateSessionBookFrame](TimeTravelZF/CertificateSessionBookFrame.lean) recovers the scanner proof at the maximal occurrence and excludes Keep 2 and every singleton book selection with a checked child. The cell projections and inclusion proof use fixed arithmetic schemata. The child check keeps the actual variable scanner. The remaining scanner alternatives and the service transition still require proofs.
[CertificateSessionPruneTrial](TimeTravelZF/CertificateSessionPruneTrial.lean) checks a conditional reduction through the eight literal and basic rules. Given the direct exclusions, the remaining four refutations in these layers concern successor, instantiation, split and clash. The child scanner stays fixed. The outer books, remaining alternatives, service transition, launch and generator are open.
[CertificateScanTableFrame](TimeTravelZF/CertificateScanTableFrame.lean) opens the actual scanner at the last occurrence. Two quantifier-free inductions prove that each child lookup returns its own scan result, even for equal child addresses. The root test can now be classified once the code of the scanner parameter is unpacked.
[CertificateScanTableClassify](TimeTravelZF/CertificateScanTableClassify.lean) eliminates the entire finite list of fixed book alternatives. Each child is checked at its actual index and promoted through the outer scan. The proof assumes failure of the two lookup tests and exclusion of restriction. It leaves the inner scanner on both children. The lookup cases, agreement with the parameter code and lifting the remaining rule checks are open.
[CertificateScanTableResidual](TimeTravelZF/CertificateScanTableResidual.lean) checks the reduction in the actual trial for a controller assembled from a residual rule and an outer lookup. The proof transports the scanner and the direct exclusions to a second interpretation without changing the saved context. It promotes positive child results through both tables and eliminates the fixed books and four disabled rules. The two lookup cases, four remaining literal cases, residual rule, identification with the eventual launch code, service transition and generator remain open.
[CertificateScanTableLookupFrame](TimeTravelZF/CertificateScanTableLookupFrame.lean) reduces the fixed lookup to its remaining quoted sites in the original trial. The auxiliary scanner needs only clash and the fixed index. Instantiation uses the clash child directly. A checked transfer sends positive answers from this scanner through the reader and both lookup layers. The remaining site refutations, outer lookup, four literal cases, residual rule, launch, service and generator are open.
[CertificateScanTableFiltered](TimeTravelZF/CertificateScanTableFiltered.lean) uses the two direct set exclusions to remove insertion and collection from the finite lookup list. The controller and the reader compare the same two tests at the zero scanner. The numerical binder and remaining leaves still require their respective handlers.
[CertificateScanTableOrdinary](TimeTravelZF/CertificateScanTableOrdinary.lean) separates numerical witnesses and instances from ordinary terminal leaves. Each required key belongs to the actual menu. The witness child check transfers to the full scanner. Proving that the reply excludes these tests and handling the remaining leaves are still open.
[CertificateScanTableReply](TimeTravelZF/CertificateScanTableReply.lean) turns one disabled combined gate into exclusion of the fixed numerical cases and a disabled underlying gate. The reflected program equals the key of the controller table. The actual disabled gate, ordinary cases and remaining controller obligations are open.
[CertificateScanTableGateElim](TimeTravelZF/CertificateScanTableGateElim.lean) locates the tests for 18 terminal constructors in the controller and pulls their exclusions through ten stages and the arithmetic table. The remaining fixed addresses require arithmetic handling. The combined gate must still be proved disabled.
[CertificateScanTableResolved](TimeTravelZF/CertificateScanTableResolved.lean) eliminates the full fixed address list under the combined gate exclusion. Calculation and row equality use their table tests. The nonzero case follows from the registered numerical equations. The controller supplies the required paths under the catalogue identity. The gate exclusion, four other rules, outer lookup, residual scanner and service step remain open.
[CertificateScanTableLiteralRoute](TimeTravelZF/CertificateScanTableLiteralRoute.lean) reduces the concrete controller to the tower scanner. A disabled literal table excludes the successor and all parameter rules. The matrix root is checked through the outer lookup and the short restriction is eliminated. This procedure uses a formula-dependent capacity. The uniform coded version, outer lookup exclusion, three direct rules, gate exclusion and service step remain open.
[CertificateSessionFinalTrial](TimeTravelZF/CertificateSessionFinalTrial.lean) proves that any active service starting at the last register clock must deliver a certified numerical answer under the transition contract. Returning would put a later occurrence in the register. Applying numerical rejection to arbitrary answers and constructing the service starts remain open.
[CertificateSessionIdleConsequence](TimeTravelZF/CertificateSessionIdleConsequence.lean) eliminates both local witnesses before using the numerical exclusion for an arbitrary answering state. This retains the transition contract in its original scope. The new exclusion must still be constructed, along with the transition and the proof that a service can start at the last register.
[One certificate for all replies](TimeTravelZF/CertificateSessionFreeConsequence.lean) reduces both numerical cases to a single contradiction at an arbitrary state. The remaining checks are that contradiction, the transition and the last-register restart.
[The arbitrary reply contradiction](TimeTravelZF/CertificateFreeReply.lean) is checked in the lifted context with only the reply certificate added. Run `node generate-free-reply.mjs` from the repository root to regenerate the ordinary Lean declarations.
[Controller reduction](TimeTravelZF/CertificateRestartController.lean) now requires exactly two controller premises in `RestartCases`. The proof of `rejectInitial` uses `numericalContradictionFree`, and `restartContradiction` applies the direct screen to this rejection.
The [nine-way selector](TimeTravelZF/CertificateSessionDispatchAll.lean) tests modes 6–9, then 1–4. [The fallback context](TimeTravelZF/CertificateSessionModeResidual.lean) recovers the input and negative tests for mode 5. The individual state changes remain to be proved.
[Mode five](TimeTravelZF/CertificateSessionFifthLive.lean) follows from the eight negative tests and the original call. The address cannot be a catalogue entry because the second mode test failed. [The object proof](TimeTravelZF/CertificateSessionModeCapacity.lean) explicitly reserves the fifth-mode law in the slot bound.
[Four dynamic return machines](TimeTravelZF/CertificateSessionDynamicOutput.lean) compile to binary terms. [Their branch proofs](TimeTravelZF/CertificateSessionOutputBranches.lean) verify the clock increments and both membership tests given the updated pages, grade and queue.
[The first service trip](TimeTravelZF/CertificateSessionWaitingReload.lean) now recovers the waiting queue, landing row, labels and reloaded proof data for direct and redirected calls.
[The second service step](TimeTravelZF/CertificateSessionOfferStep.lean) selects both commands from the actual stored request. The reply receives the post-step register and retains the pre-step register inside the request.
[Direct replies](TimeTravelZF/CertificateSessionDirectReplies.lean) identify the roof and collection queues with the exact messages expected by the controller. The four output programs read the restart register, including the handle used in the graph case.
[Direct dispatch](TimeTravelZF/CertificateSessionDirectDispatch.lean) derives both the instruction and the exact queue for modes six and seven from the active state and dispatch test. The four special instructions share one checked certificate.
[Indexed travel](TimeTravelZF/CertificateSessionIndexedTravel.lean) advances the restart register for a draw or a pair at any legal level. Given live fuel and the level bound, both procedures preserve grade one and compute the log, board, tape and credit change.
[Approved moves](TimeTravelZF/CertificateSessionApprovedMove.lean) recover live fuel from the saved page and the physical return. A boundary approval then supplies all prerequisites for the roof and collection transitions.
[Direct records](TimeTravelZF/CertificateSessionDirectRecord.lean) derive the actual approval, instruction, reply, live fuel, level bound and graded successor from each screened direct dispatch. Both callback classifications use the same saved occurrence.
[Direct return rows](TimeTravelZF/CertificateSessionDirectRows.lean) combine the new tag tape and matching log length with the checked grade and queue. The roof case reuses its original journal. The collection case requires a checked extension.
[Roof cargo](TimeTravelZF/CertificateSessionRoofCargo.lean) transports the complete file, page tests and funding across a roof draw. The first archived page is independent of the selected level. The collection pair preserves the reserves of the old journal.
[The roof arm](TimeTravelZF/CertificateSessionRoofReturn.lean) now advances the actual controller from the active state, dispatch and mode-six test under the stated program equations and slot capacities. The stored denial, geometry and ownership of the rebuilt tree are proved internally.
[Graph and counter records](TimeTravelZF/CertificateSessionCallbackRecord.lean) derive both callback moves, the exact padded labels and the two intermediate queues. The graph queue already contains the final message under tag nineteen. The counter queue retains its caller under tag eighteen.
[Collection return](TimeTravelZF/CertificateSessionCollectionReturnAt.lean) constructs the graph callback, verifies its journal entry, and restores both proof inputs after the paired draw. The remaining numeric premise is the price of the callback formula in the packed budget.
[The collection arm](TimeTravelZF/CertificateSessionCollectionReturn.lean) pays for the graph callback from the compiled fuel channel, including at zero boundaries. The graph path also checks its third command, remaining fuel and final grade.
[Graph returns](TimeTravelZF/CertificateSessionGraphRows.lean) now carry the old journal and page funding across both pairs, register the counter callback, and assemble a return given the remaining file and item evidence. The counter path also checks its next command and reply.
[Counter travel](TimeTravelZF/CertificateSessionCounterLast.lean) uses the saved reserve and the actual draw to prove legality and recover the pasted board, archive, grade and tape. The graph file now transfers across both pairs given its allocation facts.
[Graph return assembly](TimeTravelZF/CertificateSessionGraphReturnAt.lean) checks the positive item and the transported denial given the graph allocation facts. Counter travel preserves the labels and transports the file and page checks, leaving the two returned items to supply.
[The graph branch](TimeTravelZF/CertificateSessionGraphReturn.lean) derives allocation, the live frame and the reserve from the waiting record. The graph and collection branches now share the compiled price channel.
[The regular command](TimeTravelZF/CertificateSessionRegularProgram.lean) evaluates with the dynamic fuel and restart policy. Its checked arithmetic row and three clock increments reduce advancement to readiness of the newly written register.
[All four special cases](TimeTravelZF/CertificateSessionSpecialReturns.lean) now derive their complete return rows. The dispatch tables preserve the ordinary handlers, and the counter case derives both items from the saved witness and the copied board.
[The regular trace](TimeTravelZF/CertificateSessionRegularTrace.lean) recovers the overlap, checks the reset, and uses its fresh fuel to draw the pair. It proves the queued response, both register transitions and label synchronization.
[The complete regular arm](TimeTravelZF/CertificateSessionRegularArm.lean) now proves advancement from active state, dispatch, skipped special cases and mode 1. It derives the new journal, both archived dependencies and the conflicting witness after the reset and pair.
[Pair dispatch](TimeTravelZF/CertificateSessionPairDispatch.lean) checks the left travel command and the right pair command, together with the two distinct queued responses. Both branches use the same restored insertion evidence.
[The controller tables](TimeTravelZF/CertificateSessionControllerTables.lean) use one search for both minimum outputs. [The branch assembly](TimeTravelZF/CertificateSessionControllerBranches.lean) separates the minimum certificate from the fixed branches. For a given finite list, minimum selection still needs a restart proof at every matching entry.
[The left travel rule](TimeTravelZF/CertificateSessionPairLeft.lean) checks the guard and the four physical outputs from a completed request. [The restart reduction](TimeTravelZF/CertificateSessionHistoryStartController.lean) permits the final return to occur at or after the recorded clock.
[Mode 4](TimeTravelZF/CertificateSessionPairModeArm.lean) now has a checked ordinary arm under capacity, site and table hypotheses. [Mode 3](TimeTravelZF/CertificateSessionPairLeftOpen.lean) can recover the completed travel request from the saved mark and the checked waiting data.
[The mode 3 transition](TimeTravelZF/CertificateSessionPairLeftMove.lean) reads the selected reserve row and proves the travel guard, prefix extension, grade bound, and next register equations.
[The eight fixed services](TimeTravelZF/CertificateSessionFixedServices.lean) now assemble directly from the site and controller equations, fuel channel and capacity bounds. For a finite catalogue, the remaining mode requires its gate equation and per-entry restart certificates.
[The fixed controller](TimeTravelZF/CertificateSessionWidthServices.lean) needs a single width bound. [The catalogue induction](TimeTravelZF/CertificateSessionMinimumHistory.lean) reduces the variable case to checked template and code equations. [Scanner launch](TimeTravelZF/CertificateSessionHistoryStartRouted.lean) isolates the remaining scanner cases.
[Catalogue agreement](TimeTravelZF/CertificateSessionMinimumGateBind.lean) compiles the funded gate from a separate inner search channel. [Proposal validation](TimeTravelZF/CertificateSessionMinimumProposal.lean) checks the complete candidate sequent and requires an independent proof on the empty branch.
[The synchronized catalogue](TimeTravelZF/CertificateSessionMinimumGateExact.lean) computes the exact legacy gate and the underlying unary search together, using the ordering of the input catalogue.
[The frame decoder](TimeTravelZF/CertificateSessionMinimumFrameTransfer.lean) protects the width-dependent context and arguments and proves that decoding the packed launch preserves every formula under all binder shifts. [Search ports](TimeTravelZF/CertificateSessionMinimumSearchPorts.lean) give the three program equations in PRA.
[The shared-channel tactic](TimeTravelZF/CertificateSessionMinimumDerive.lean) constructs explicit sufficient widths and proofs that changing the temporary channels preserves the rendered program. It covers the [active controller state](TimeTravelZF/CertificateSessionMinimumDeriveState.lean), physical supply, policy, selected ticket and update.
[The per-entry restart](TimeTravelZF/CertificateSessionMinimumRestartEntry.lean) derives the next active state directly from the physical ticket and update equations. The old fixed catalogue still supplies both observations by projection.
[The launch reduction](TimeTravelZF/CertificateSessionGeneratedLaunch.lean) uses a checked catalogue proof and the remaining scanner cases. [The finite list theorem](TimeTravelZF/CertificateSessionMinimumList.lean) derives every restart for a fixed list from the per-formula width bounds.
[The variable catalogue proof](TimeTravelZF/CertificateSessionMinimumClosePack.lean) checks the nil and cons templates and derives the minimum history row for the selected list. It requires a correctly installed frame, its packed data equations and explicit width bounds. Proving that selection preserves each genuine input is a separate obligation.
[The return plan](TimeTravelZF/CertificateSessionMinimumReturnPlan.lean) closes the controller return case for every expressible scanner proposal. The minimum case and scanner use the same selected history. The remaining argument to both generator theorems is the initial launch proof for that history predicate.
[Two additional controller programs](TimeTravelZF/CertificateSessionMinimumPhysicalPlan.lean) can now depend on the input. The packed frame carries their codes through the catalogue check. The return proof applies to these programs even when the proposed list is rejected. Establishing the first history still requires the correct physical actions and admission of the genuine codes.
[The physical controller and catalogue reader](TimeTravelZF/CertificateSessionMinimumPhysicalPackage.lean) can be chosen before the proof bound. The return derivation is unconditional on successful selection. Given the uniform bound on entry proofs, the chosen list agrees with the intended catalogue on all genuine inputs. This agreement is a Lean evaluation theorem. The first-history argument must still use checked deductions in PRA.
[The two scanner checks](TimeTravelZF/CertificateSessionMinimumTwin.lean) jointly select a scanner and a menu. The checked proofs exclude a stalled last register in the seed context and the return context. The zero fallback supports these exclusions but cannot recognize the initial proof. Initial recognition still requires a proof in PRA.
[The seed certificate](TimeTravelZF/CertificateSessionMinimumLockFinish.lean) now enters the existing return checker. If the seed check fails, a valid proof at width zero forces rejection at the strictly positive return width. The seed row and the return proof therefore use the same selected scanner. Acceptance on admissible inputs remains open.
[The seed and return proofs](TimeTravelZF/CertificateSessionMinimumSeedEnd.lean) now use a single catalogue and scanner. Both contexts have checked minimum rows after either fallback. For expressible proposals the templates exist. The two remaining inputs to the reflection generator are the checked entry into the seed and the conversion of its free result into a contradiction under the launch assumptions.
[The initial history](TimeTravelZF/CertificateSessionMinimumSeedOutcome.lean) uses the original tape as predecessor. The checked change of variables identifies the launch denial with the extension denial for the real journal and credit predicate. Its application needs a proper step, legality and a saved record. These witnesses and the initial entry still have to be supplied.
[The initial reply](TimeTravelZF/CertificateSessionMinimumSeedAdvance.lean) determines a new tape. The certificate gives an extension of the original tape by the elapsed clock count. Appending travel and draw proves strict progress even at clock zero. The layout fixes the three shared inputs and the initial row, leaving six data fields for the arithmetic root.
[The restart bound](TimeTravelZF/CertificateSessionMinimumCommonLimit.lean) supplies one primitive recursive search bound for both catalogue checks before their templates are chosen. The proof handles numerical substitution under binders, term evaluation, and both branches of the minimum rule. Lean uses classical choice to extract uniform majorants. Every proposed proof still passes the object checker. This leaves scanner initialization and the first legal stored successor open.
[The initial reply](TimeTravelZF/CertificateSessionMinimumSeedDeliver.lean) follows from two checks on the opening log. Its entries must carry the required answers and have enough credit. The proof recovers the actual ticket, redeems its payment and supplies the saved record to the trial. The root answer still requires the arithmetic challenge and the link to the specialized formula.
[The seed reply](TimeTravelZF/CertificateSessionMinimumSeedAnswerRoot.lean) now needs only the challenge and agreement for the new root ticket. Prior recognition is proved for zero and positive levels. [The syntax compiler](TimeTravelZF/CertificateSessionMinimumSeedDepthCompile.lean) turns eleven fixed constructor deductions into a checked recursive program. [The walk comparison](TimeTravelZF/CertificateSessionMinimumSeedWalkSteps.lean) handles separate allowances on the two sides of a binder. Applying the compiler to that comparison still requires the constructor certificates.
[The initial answer and site checks](TimeTravelZF/CertificateSessionMinimumSeedPhysicalAnswer.lean) are verified for arbitrary finite levels and number parameters. The source comparison uses the checked syntax compiler for every constructor. The challenge compares the packed tuple with the actual variables under binders. Both proofs operate on an admissible formula code. This closes the reply branch. The ordinary entry and the final generator remain open.
[The diagonal field check](TimeTravelZF/CertificateSessionMinimumSeedFieldRoot.lean) now has a uniform PRA certificate for an admissible formula at any valid field argument. The syntax compiler checks comparisons, negation, conjunction and the increased depth at a binder. The initial ordinary entry and final reflection generator remain open.
[The initial rows and ordinary launch reduction](TimeTravelZF/CertificateSessionMinimumSeedFieldReduction.lean) cover every finite level. The prior rows use the empty book at zero and the registered service book at successor levels. The diagonal field proof and the price with one extra successor justify inserting the actual arithmetic formula. Together with the verified cargo, availability and site checks this reduces ordinary entry to the scanner check. The scanner, setup hypotheses and final generator remain open.
[The context compiler](TimeTravelZF/CertificateSessionMinimumContextFamily.lean) produces one expressible proof program for a family of varying frames and stacks. It checks the rule once at a packed input and uses PRA substitution to transport the sequent to every actual stack. This supplies proof codes for fixed procedures under the two scanner contexts. The actual menu exclusions and scanner transcript remain open.
[Fixed dispatch proofs](TimeTravelZF/CertificateSessionMinimumContextGap.lean) handle the arithmetic and numerical menus, graph and downward steps, and both outcomes of gap tests using the same reply program.
[The fixed table](TimeTravelZF/CertificateSessionMinimumContextAssembly.lean) covers every registered gate. Its rejection proof takes six residual cases. [Upward row transport](TimeTravelZF/CertificateSessionMinimumContextUpward.lean) handles one of them using the initial tag invariant and checked prefix induction to recover the destination archive.
[The fixed table reduction](TimeTravelZF/CertificateSessionMinimumContextThree.lean) now supplies upward rows, bank existence and common roofs. The two high draws use the level parameter k, with the previous tree retained for the two endpoint bounds. Three response families remain as explicit inputs to this reduction.
[The fixed table now reduces to the least rule](TimeTravelZF/CertificateSessionMinimumContextOne.lean). Row supply uses a quantifier-free induction on the appended row length to preserve the variable set-log checks and archive. The regular rule constructs a later active return after two controller steps.
[Controller widths](TimeTravelZF/CertificateSessionMinimumSeedProposalBookClosure.lean) establishes reduceEntries for arbitrary k from two catalogue equalities. Both width proofs and both directions of the syntax induction are supplied internally.

[The assembled transfer](TimeTravelZF/CertificateSessionMinimumSeedProposalBookReduction.lean) uses [atomic descent](TimeTravelZF/CertificateSessionMinimumSeedProposalBookDispatch.lean) and [binder descent](TimeTravelZF/CertificateSessionMinimumSeedProposalRelatedDescentBinder.lean) in both directions. The remaining premises of reduceWidth are the controller library including two variable proofs and the two program width certificates.

[Book specialization](TimeTravelZF/CertificateSessionMinimumSeedProposalBookRecipe.lean) constructs and checks the proof tree for any matching sequence of object and numerical arguments. Each step preserves the original context. [Numerical substitution](TimeTravelZF/CertificateSessionMinimumSeedProposalBookShift.lean) checks that inserting another argument preserves previously raised terms at the right depth.

[The controller reduction](TimeTravelZF/CertificateSessionMinimumSeedProposalBookResult.lean) supplies the concrete substitution, fixed books and size bounds. Its three premises are body syntax, body acceptance and the read traversal for that same body. [Lookup rejection](TimeTravelZF/CertificateSessionMinimumSeedProposalBookRule.lean) uses all seven local hypotheses.

[Numerical instantiation](TimeTravelZF/CertificateSessionMinimumSeedProposalApplyCert.lean) preserves all six checks given the substitution scheme. [The controller](TimeTravelZF/CertificateSessionMinimumSeedProposalApplyResult.lean) projects the witness and instantiation gates from a single prefix. A concrete scheme remains required.

[Bank existence and common roof](TimeTravelZF/CertificateSessionMinimumSeedProposalDirectResult.lean) now use their two existing responses on both launches. [The direct gate proof](TimeTravelZF/CertificateSessionMinimumSeedProposalDirectGate.lean) checks the actual node and context together.

[Numerical opening at a path](TimeTravelZF/CertificateSessionMinimumSeedProposalRelatedIntegrated.lean) consumes the actual witness rejection. The reduction still requires a checked generated tree and a proof of its reads.

[The scanner-dependent witness reply](TimeTravelZF/CertificateSessionMinimumSeedProposalRelatedStop.lean) now uses the concrete numerical transport. [Both launches](TimeTravelZF/CertificateSessionMinimumSeedProposalRelatedLaunch.lean) preserve its rejection and all earlier checks. The path and read obligations remain explicit.

[Numerical projection agreement](TimeTravelZF/CertificateSessionMinimumSeedProposalRelatedWalkAgreement.lean) holds under arbitrary nested binders. The checked induction compares the two traversal addresses even when the lifted formula has a different code length.

[Numerical witness opening on a coded context](TimeTravelZF/CertificateSessionMinimumSeedProposalRelatedOpen.lean) preserves all four groups of row checks given local transport at each occupied index. The numerical transport instance is still required.

[The path controller now includes ledger and case-split tickets](TimeTravelZF/CertificateSessionMinimumSeedProposalOuterTicket.lean). Its introduction rules check each side condition and use the same physical menu that the denial proofs read.

[The path dispatcher is connected to the opening proof](TimeTravelZF/CertificateSessionMinimumSeedProposalOuterInstalled.lean). It covers the structural and graph rules, supply and arithmetic nodes with certified receipts. The generated tree still needs a proof of these local checks.

[The saved numerical read is verified](TimeTravelZF/CertificateSessionMinimumSeedNumberSavedRead.lean). The [bounded iteration compiler](TimeTravelZF/CertificateSessionMinimumRowIteration.lean) turns a checked step into a primitive recursive certificate and a PRA proof. Three instances recover the exact saved variable at any legal index.

[Visited-node access and numerical projections](TimeTravelZF/CertificateSessionMinimumSeedNumberSavedSingle.lean) now include the occurrence proof, bounded saved-list lookup and the checked action of a compiled term on a register.

[The path loop receives the indexed menu](TimeTravelZF/CertificateSessionMinimumSeedProposalStockLaunch.lean). Every additional assumption is discharged against a checked physical row. The common path obligation now ranges over an explicit stack.

[Additional gate exclusions reach both launch entries](TimeTravelZF/CertificateSessionMinimumSeedProposalExtraLaunch.lean). The reduction accepts a finite extension of the physical menu and exposes each negative row to the path proof.

[The main closed-use branch is checked](TimeTravelZF/CertificateSessionMinimumSeedProposalMainBatch.lean). The proof checks the root context, literal child, positive path-table test and actual gate parse, then discharges this branch in both scanner contexts.

[The controller is installed for every k](TimeTravelZF/CertificateSessionMinimumSeedProposalChosen.lean). The reduction needs two proofs for the same program, one that the outer scanner covers its branches and one that the script runs.

[Both scanner entries use the same installed controller](TimeTravelZF/CertificateSessionMinimumSeedProposalBoth.lean). The parameter case now follows from the physical stock and two checked promotions. The remaining dynamic checks concern paths and the main branch.

[Both physical contexts survive mounting](TimeTravelZF/CertificateSessionMinimumSeedProposalMount.lean). The prepared input depends on the fuel marker. A structural calculation gives a width bound independent of the eventual frame, and PRA transports the two stacks through the extra scanner guard.

[The scanner can recover its catalogue prefix](TimeTravelZF/CertificateSessionMinimumSeedProposalRestricted.lean). A PRA list induction recovers the variable prefix from the exact argument supplied at launch. Both generated codes can therefore use proofs specialized to the fixed suffix.

[Both launch checks now reduce to explicit scanner obligations](TimeTravelZF/CertificateSessionMinimumSeedProposalReduction.lean). The physical menu includes a separate successor response. The generator laws still require an installation with compatible contexts, the inner script and the remaining branch proofs.

[The outer comparison and tuple recursion](TimeTravelZF/CertificateSessionMinimumSeedScannerEngineThrough.lean) now give the scanner continuation from checks of the inner group script, including its width. The comparison calls constructor induction on the translated formula code.

[Constructor induction for the translated body](TimeTravelZF/CertificateSessionMinimumBodyInduction.lean) works on a variable arithmetic formula code in PRA. It propagates a checked predicate through both term slots, the atomic comparison and each guarded quantifier.

[All twelve formula cases of the dynamic controller are certified](TimeTravelZF/CertificateSessionMinimumContextTableCertified.lean). The paired term scan handles malformed lookups. A checked induction on coded subformulas verifies the agreement proof against the exact symbols generated by the migration scan. The controller still needs the physical source and routing evidence.

[Both generator laws reduce to the scanner family](TimeTravelZF/CertificateSessionMinimumSeedSelectedReduction.lean). The finite fallback, entry reduction and answer are checked. The [combined table](TimeTravelZF/CertificateSessionMinimumContextTableBatch.lean) still requires the dynamic certificates, routing and source evidence. The existing Uniform.canonicalTarget identifies the unary target.

[The two restart checks preserve the fixed catalogue](TimeTravelZF/CertificateSessionMinimumSeedSelectionCatalogue.lean). The [conditional launch](TimeTravelZF/CertificateSessionMinimumSeedSelectionLaunch.lean) uses a separate checked proof of the fixed suffix on failure. The concrete launch premises and identification of the target remain open.

[Both gate laws are verified for the physical frame](TimeTravelZF/CertificateSessionMinimumContextStockPhysical.lean). The admission proof handles an arbitrary coded prefix before the fixed catalogue. The combined result still requires the routing and source premises.

[The fixed table has a checked handler for every opcode](TimeTravelZF/CertificateSessionMinimumContextStock.lean). The least rule reads the selected journal entry and pays from the stored record or the site gate. The combined theorem requires the gate to charge zero-address entries and admit the listed minimum requests. The two stalled contexts supply the initial tags.
[Command assembly](TimeTravelZF/CertificateSessionCommandProof.lean) combines checked conditional branches and closes a transition derivation on three variables. [Restart assembly](TimeTravelZF/CertificateSessionRestartData.lean) extracts the final register, disabled rules, missed bound and source availability.

### Construction history

[History induction](TimeTravelZF/BoundaryTIInduction.lean) yields induction
for every arithmetic formula with parameters. For a proposed counterexample
at m choose budget m+1. The opening draw leaves m units of fuel. Consider
legal histories for which the formula fails at the remaining fuel. The
base case excludes zero. Drawing one level-zero roof spends a unit, so
contraposition of the induction step keeps the extension in the family.
A maximal history is impossible. This argument uses the variable budget
of the history scheme.

[Schedule termination](TimeTravelZF/BoundaryTIStop.lean) follows by applying
maximality to the histories attained at some index of a single schedule.
This gives an interpretation of stopping deductions in the history scheme.

For a fixed arithmetic conclusion the [signed table](TimeTravelZF/BoundaryTIOracleTable.lean)
lists both signs of each subformula. A request supplies an occurrence index,
a tuple and a challenge. The [PRA answer proof](TimeTravelZF/BoundaryTIOracleRun.lean)
gives an existential reply from a true signed entry. Positive existential
entries use the reply as the witness. Negative existential entries accept
the challenge as an arbitrary instance. For a failed conjunction the reply
selects a failed factor. These proofs are independent of the formulas
in the input set-theoretic deduction. Integrating the answers into the
physical controller remains necessary.

The checked conclusion now gives an object-level PRA proof of a joint
initial condition. It retains the denial in the compiled context and supplies
the negative signed entry at the actual parameters. The history induction
rule in `BoundaryTILocal` reduces reflection to initialization after the
opening draw and progress at a single annotated state. A local move can
use a bound oracle answer. Its private record may change freely, while
proper extension concerns only the public history. The rule is conditional.
An invariant and physical transitions for the extra denial are still needed.

For the numerical part, `NumericBridge.selectCall` proves a local
alternative in PRA. If a valid, deeply checked certificate agrees in
shape and evaluated code with a false numerical formula, a single
number selects a negative occurrence with a true body. The proof
projects actual witnesses at numerical existentials. Equality and
strict inequality terminate the search by contradiction. This leaves
construction of the positive argument, registration of the negative
callbacks, and the checked transfer from the set translation open.

The subsequent numerical argument construction in `Witness.produce`
packs choices for a true formula into one number. `NumericBridge.dispatch`
takes a checked incoming certificate and a saved negative entry. It
identifies a caller with the reversed numerical link, supplies a witness
for the body, and validates the list of newly required negative facts.
This still requires a physical certificate for the argument and journal
entries implementing the new facts. The initial call also requires
the checked transfer to numerical syntax.

`NumericBridge.emit` now constructs the evidence and physical tree
from the witness and a directory of callbacks. `returnProof` proves
validity and the recursive numerical checks after copying to the
actual caller. Its journal premise concerns precisely the negative
leaves of the positive argument. `sendDirect` discharges it for
arguments made of atoms, conjunctions and existential quantifiers.
Journal allocation and the other controller invariants remain open.

The boundary version now uses the nested table checker. Given a saved
negative fact, `NumericBridge.Tower.dispatch` selects the caller and
recovers its page and credit information. `Tower.argument` verifies
the emitted argument against that checker, the board and label tests,
and the recursive numerical checks. It requires allocated records
for negative leaves and a budget of at least the negation depth plus
two. Constructing those records and preserving the other controller
invariants through an actual move remain separate obligations.

`Tower.buildArgument` removes the allocation premise. Given one
fresh pair satisfying the game conditions, enough budget, a live frame,
and the numerical witness, it appends an entry for every negative leaf
and checks the argument in the resulting journal. Entries use separate
references and retain their own numerical environments. The destination
remains available after all the insertions. The proof does not yet
supply the paid moves or the global controller invariants.

[Transfer](TimeTravelZF/BoundaryTITransferOperations.lean) packages thirteen
closed auxiliary proofs for arithmetic. The application lemmas instantiate
number variables before object variables and use only logical rules at the
call sites. The PRA proof `allThirteen` checks a program that cuts these
proofs into a continuation, given its check under the extended scanner and
a cut rule in the original scanner. Replay of the extended scanner and
generation of the continuation remain separate obligations.

[Transfer routing](TimeTravelZF/BoundaryTITransferRoute.lean) now checks
which closed proof a transfer cut selects and validates its lowered root.
Every listed path resolves to a valid site. The extended catalogs cover
numerical binders, applications and both the predicate and term for each
minimum request. The minimum instruction proof stops at the input to the
drawing rule. Incorporating the enlarged gate into that rule and proving
global replay remain open.

[Minimum draw](TimeTravelZF/BoundaryTITransferLaunch.lean) discharges
the drawing step for every reachable minimum request in a transfer book.
The expanded controller uses the same predicate list in its gate, archive
invariant and deduction. Lean checks the transformed declarations and
the resulting closed PRA proof. Connecting the expanded controller to
the arithmetic continuation and all remaining moves is still required.

[Runtime numerals](TimeTravelZF/BoundaryTILiteralReturn.lean) give a
closed PRA deduction for opening matching numerical binders at any
input value. Quantifier-free induction verifies the numeral evaluator
and protected projection. The formula proof tracks the removed slot
under further number binders. At each fixed input the generated syntax
agrees with the auxiliary calculus substitution, including object indices.
This addresses the numerical label comparison for the return step.

[Literal applications](TimeTravelZF/BoundaryTILiteralSuccessor.lean)
compile the instantiated body, check the exact terminal cell and verify
its cut width. The scanner obtains the value by evaluating the argument
in the empty frame and checks the entire cell against its reconstruction.
The successor instance combines this rule with all thirteen closed cuts.
It requires a checked continuation under the new assumptions and a
matching saved binder for replay.

[Successor step](TimeTravelZF/BoundaryTILiteralAdvance.lean) discharges
that continuation for the numeral reader. Given two object slots, a
representative of the input, its set-theoretic successor and a denial
that the successor represents the next number, the program produces
a checked proof at the original context and width. It instantiates
the two objects and uses a single conjunction cut. The closed PRA
deduction quantifies over the input, context and width.

[Reading a ZF numeral](TimeTravelZF/BoundaryTIReaderCut.lean)
uses quantifier-free induction on the length of the numeral. For target
p and stage i the available width is d + (p − i), so taking one more
witness provides exactly the width required by the previous stage.
A second induction identifies the formula with the rendering of the
ZF numeral program. The resulting closed PRA deduction cuts the
representative into any checked continuation with at least one object
slot. The transfer of tuples and arbitrary formulas is still needed.

[Tuple opening](TimeTravelZF/BoundaryTITupleCompile.lean) extends the
reader to all parameters of each fixed arithmetic formula. The program
opens the actual conclusion code, reading the tuple in reverse order so
that the first variable ends in slot zero. It supplies the translated
matrix, the least inductive set, each representative at the original
index and an object-invariant denial. Its remaining premise is a
checked deduction in this matrix context.

The closed matrix theorem quantifies over all the numbers and object
representatives, including unused parameters. Assemble.reduce groups the
opened hypotheses into its conjunction by checked cuts. It still requires
a checked refutation with that conjunction present.

Specialize.returnBody opens matching numerical binders at the same
runtime value, even after different earlier substitutions. Specialize.refute
checks the entire sequence of object instantiations down to the clash with
the grouped facts. Its numerical premises still need to be opened.

Specialize.reduceInPRA now opens those premises. For each formula
and arity bound it checks a primitive recursive auxiliary refutation
given the rendered arithmetic target and the opposite numerical
formula in the same context. Each numerical rule recovers all earlier
values from the representative rows and tests the reconstructed cell.
Replay of this extended scanner remains a separate obligation.

Specialize.rootInPRA now starts from the actual theory proof predicate,
including the zero-boundary case. It cuts the checked conclusion against
the transfer refutation. Specialize.seedInPRA also initializes the
arithmetic facts when the conclusion is false. Specialize.replayInPRA
preserves shape and evaluated agreement at one numerical opening, and
Specialize.first routes an archived argument to the arithmetic service.
The global controller must still supply the archive and preserve its invariants.

Volume.startInPRA checks the same root with a scanner that can also
resume at any site of the formula-specific proof or the fixed proofs.
Volume.allCases and Volume.route split successful scans into the source,
ordinary, numerical and closed proof cases. The minimum draw now
uses a catalogue parameter shared across the two collections.
Volume.reflect still requires the initial annotation and progress deductions.

Funded.opening proves nonemptiness at the actual bank draw. Funded.beginInPRA
establishes the local instruction invariant at the compiled root, with
separate allowances for the tree, the arithmetic service and the tower.
The generated controller declarations take these parameters explicitly.
The saved denial still has to be installed and served through the journal.

ArithmeticSeed.prepareInPRA installs the denial with mode 11, matching
the first signed fact. It preserves the existing context rows and verifies
the local instruction at the resulting context. With no boundaries it
starts from empty rows. Its conclusion does not assert that the entire
controller register has been initialized.

Provenance.intact checks every row against the old gate or a signed
arithmetic occurrence with an evaluated formula, numerical tuple and
negative truth. ArithmeticSeed.trustedInPRA checks the initial log.
Provenance.write preserves this invariant down both sides of a
conjunction and through existential witnesses in a numerical reply.

Provenance.reenter reads the slot of the actual recovered pointer.
It routes a prior row to the legacy handler. For an arithmetic row it
recovers the exact negative occurrence, reopens both bound witnesses
and gives the handler the matching slots and offer for a separately
checked incoming argument. The two certificates can differ.

Provenance.respond reduces every numerical call at a funded site to
the legacy case or a reply with an updated journal and a certified
argument. The working object list can be cleared because the arithmetic
body only reads numerical bindings. Provenance.follow permits another
lookup from this reply. The funding and physical transition obligations
remain separate.

Provenance.step now realizes the pair by a charged Draw. With a ready
row, available credit, free pointer, positive width, sufficient budget,
intact journal and checked incoming call outside the old gate, the
successor handler obtains a proper legal extension and an arithmetic
handoff. The proof transports the destination and incoming tree through
the debit and both births.

Provenance.solvent bounds fuel on the page saved at each arithmetic
address. ArithmeticSeed.savedFunds proves this at initialization for
all boundary counts. Provenance.awaken derives a proper legal return,
free pointer, positive width and a formula-dependent fuel bound.
Provenance.ferry copies the incoming argument through that same return
and retains its numerical agreement with the saved row.

Provenance.routeAll combines Time Travel and Draw into one local
inference. A ready grade-one row and checked call with both journal
invariants reduce to a legacy handler or a continuation on a proper
legal extension with both invariants restored. The grade bound descends
through the actual occurrence chosen by the arithmetic branch.

Provenance.localInPRA closes the numerical step as an object-language
PRA derivation with nine universally bound inputs. A single number
codes the private state. If the target is outside the prior gate and
the header has sufficient budget, the same state predicate holds at a
strictly longer legal history. The prior gate is still an exit to
the ordinary controller.

Provenance.boundaryInU uses one history maximality instance. Given
a legal coded state and sufficient budget, a maximal history for this
predicate has a coded state accepted at the prior gate. This statement
does not assert reachability from the supplied state. The predicate
must still incorporate the ordinary controller obligations.

The initial arithmetic controller now has a closed PRA derivation for
every boundary count, including zero. It registers the service pages and
the denial in the same order as their shelf cells, verifies both page
filters and supplies all seven blank reserve rows. The reply lemmas extend
the register and filters at fixed pages. Transport across a change of
pages and the ordinary continuation still require verification.

The numerical step now preserves the journal, shelf, page filters, identity
checks and reserve tapes. Time Travel changes the board while preserving
the pages. Each of the next two Draw pages extends both tapes. The reply
appends one empty shelf cell for each new negative entry. The local
deduction `retainedStep` supplies these facts to the continuation under
the three numerical witnesses. The earlier closed induction still uses
the smaller state. The ordinary continuation remains open.

The strengthened history family in `Provenance.Full` packs the labels,
reserve tape and shelf with the other seventeen private fields. A single
code now witnesses both numerical validity and all saved records at the
same legal history. The closed local PRA proof preserves that conjunction.
The closed U proof uses one history induction instance to obtain an
ordinary receiver with those same checks. The family also requires the
active argument to satisfy `Loaded.valid`. At a negative leaf the proof
selects the precise directory slot and checks its mode against both
reserve rules. Conjunction splits the directory range and numerical
existence extends the environment before descending. The ordinary
continuation and the full reflection scheme remain open.

A numerical receiver may have a zero left field. Its source cannot
start with an object existential, since the numerical constructors have
tags 6, 7, 8, 9 and 11. The classification proof eliminates the set,
regular and boundary cases and retains the minimum catalogue in this
branch. The other branch has an ordinary continuation. In both cases
`Full.returnInU` rebuilds the checked two-entry context with the denial
first and its argument second. The history predicate also retains the
height, diagonal and bank invariants. The initial ordinary site is
checked in PRA by `ArithmeticSeed.ordinaryInPRA`. Restarting the
ordinary program and verifying the uniform generator are still open.

`Provenance.Restart.segmentInPRA` checks a restart from a supplied
row and label tape. The admission test checks readiness and the physical
invariants. On an admitted input, each nonempty prefix passing the mixed
checks yields a legal proper extension of the supplied tape at the original
budget, with the physical invariants preserved. The proof counts appended
moves from the supplied tape. It does not assume a canonical earlier run.
Proving that the ordinary dispatcher supplies passing prefixes and
transports the source records requires additional arguments.

`Restart.seedInPRA` and `Restart.returnInPRA` apply this result to the
initial arithmetic denial and to a decoded numerical return respectively.
The packed program reads the tree in its first field. PRA proves that
the recomputed fuel and the entire public header agree with the original
ones, independently of the row, labels and auxiliary controller data.
Both laws retain the premise that the proposed segment passes the checks.

For a live ordinary register and a matching rule, `Restart.cutInPRA`,
`Restart.replacementInPRA` and `Restart.insertionInPRA` prove that
the computed next register advances and supplies a legal proper extension.
Each extracts successful checks from the resulting register.
`Restart.Inspect.view` is an adapter for consumers of the safety
projection. Its other projection is reflexive and gives no information
about earlier play. Strict growth comes from `Restart.reached`.
The register still requires the ordinary proof records. Admitting a
numerical return into that register remains a separate obligation.

`Restart.directInPRA` verifies a bounded loop for reading, cut, unpacking,
witness introduction, replacement and insertion at every boundary count.
`Restart.structuralInPRA` includes clash and the two invocation modes at
positive boundary counts. Given a live starting register and admitted
row, if the requested positive length fails to produce a legal proper
extension with a ready row, the loop produces a live register outside
its menu with a nondecreasing clock. This leaves other service gates open.
The admission test now also checks the region archive, which supplies
the ordering facts needed by the invocation handlers.

The ordinary journal gate alone can reject saved arithmetic denials.
`Frozen.enterInPRA` derives two quantifier-free scans from the original
truth and credit invariants. One admits paid numerical rows with the
required formula shapes. The other checks membership in the original
journal for zero-left rows with key at least eleven. Nonzero-left writes
and service modes at most ten preserve that membership check.
`Frozen.restoreInPRA` recovers both invariants from the original journal
and the two scans on the output. The gate excludes new exceptions at
object heads and negated object heads. Plumbing both scans through the
ordinary dispatcher remains open.

The saved page and the pivot have different credits. For numerical
entries `Frozen.creditAt` uses a bound by the fixed grade of the arithmetic
sentence and the budget inequality. For legacy entries it uses the
pivot credit. `Frozen.sourceInPRA` transports every source-log check
through the change of fuel program in both directions.
`Frozen.mountSeedInPRA` and `Frozen.mountReturnInPRA` install the actual
ordinary record predicate with the enlarged gate and the frozen journal
check at time zero. The remaining dispatcher work includes preserving
this check on each branch and mounting the complete control register.

`Frozen.cutInPRA` carries the source and membership tests through a
cut, recovering truth and funding for the resulting journal. The cut
writer uses the nonzero left proof to discharge the new test.
`Frozen.runInPRA` uses the strengthened register for reading, cut,
unpacking and witness introduction at all boundary counts. If a requested
positive length fails to yield a ready legal proper extension, this loop
exits those four cases with the journal invariants and a live register.
The hypotheses include that register at the start of the block.

[Loading the rows](TimeTravelZF/BoundaryTIProvenanceFrozenLaunch.lean)
establishes the full packed row and page checks at clock zero for the
initial denial and each numerical return. Simultaneous substitution
changes the budget, pages and board together. The register also needs
a selected site and a matching queue.

[The initial run](TimeTravelZF/BoundaryTIProvenanceFrozenSeedRun.lean)
now derives the starting register directly from a proof and a denial.
The queue reads a branch from the restart payload, and the selected site
keeps its original fuel bound. For each requested positive length,
failure to obtain proper growth leaves a checked register outside the
four direct cases. Handling the other cases remains necessary.

[A numerical return](TimeTravelZF/BoundaryTIProvenanceFrozenReturn.lean)
enters the shared request dispatcher with a checked state at clock zero.
Its initializer reads the request directly. Both signs of the returned
formula occur in the argument list, and the saved grade supplies the
lower bound. This establishes entry for arbitrary origin data. It does
not yet establish progress of the shared dispatcher.

[Six direct cases](TimeTravelZF/BoundaryTIProvenanceFrozenSix.lean)
now include Replacement and insertion at every boundary count. Both
targets have head 10, which excludes the numerical exception. Their
selected callers therefore have a nonzero left field, and their
ordinary records supply the cost bound. New service writes use modes
3, 4 and 5, below the frozen numerical range.

[The shared dispatcher](TimeTravelZF/BoundaryTIProvenanceFrozenExit.lean)
can also be entered by invocation and clash. Its service test now requires
the original admission check as well as a zero left field. If the test
fails, the selected row either resumes ordinary code or is a numerical
row belonging to the original journal. Both outcomes preserve the
checked prefix. The numerical case still needs the return trip to obtain
a strict extension.

[The numerical trip](TimeTravelZF/BoundaryTIProvenanceFrozenGrowth.lean)
now gives a legal strict extension of the history at block entry, even
if the service clock is zero. The negative and positive certificates may
have distinct owners. The proof transfers the caller to the positive
owner using agreement of the two environments and keeps the positive
tree in place. A grade of at least one suffices on entry. The two new
moves add to the distance already covered in the block and the final
history carries a complete arithmetic state.

[Service iteration](TimeTravelZF/BoundaryTIProvenanceFrozenServiceResult.lean)
reduces the block argument to one transition proof. Given that proof,
quantifier-free induction yields a long checked prefix or an exit.
An ordinary exit resumes the proof, and a numerical exit gives strict
growth from the original tape. The transition parameter still has to
be discharged for the concrete service commands.

[Concrete dispatch](TimeTravelZF/BoundaryTIProvenanceFrozenDispatch.lean)
discharges that transition for each positive boundary count. Modes 1
through 5 use the selected caller's admission check. The higher requests
recover the old choice only with a mode bound, and the callback and
regularity writes preserve the numerical mask. The closed PRA proof
has no transition parameter. The zero-boundary case and the surrounding
proof interpreter remain separate obligations.

[Dispatch for every count](TimeTravelZF/BoundaryTIProvenanceFrozenAllDispatch.lean)
includes zero. Each of the four boundary services would require a slot
strictly below zero. The first two read it from the selected request,
and the other two read it from the saved page. The zero program therefore
uses only the ordinary services and the unchanged empty board.

[Returning to the interpreter](TimeTravelZF/BoundaryTIProvenanceFrozenResponse.lean)
uses a second quantifier-free induction to bound the exit clock below
by the starting clock. For a missed prefix, a call from a structural rule
or a clash either restarts with a strictly advanced register or gives a
numerical departure to a proper history extension.

[The inner cutoff](TimeTravelZF/BoundaryTIProvenanceRestartCutoff.lean)
uses arithmetic induction on histories. If every prefix passed, the
tapes at all indices of this restarted run would form a nonempty family
of legal histories with no maximal member. The private index witnesses
membership, and each successor appends a move.

[Maximum register clock](TimeTravelZF/BoundaryTIProvenanceFrozenRegisters.lean)
uses the cutoff inside the history theory. If every checked register
had a strictly later one, arithmetic induction derived from history
induction would produce a register above every bound. Its prefix check
would then contradict the cutoff. This argument does not require
determinism or an upper bound on register codes.

[Scanner case reduction](TimeTravelZF/BoundaryTIProvenanceFrozenClassify.lean)
eliminates the two restriction rules, unpack, witness, clash, cut,
split and instantiation at a greatest clock under a failed prefix and
no numerical departure. Promotion rechecks the children under the
outer scanner. The seven fields of `Remaining` record the other cases
that still require proofs.

[Shared quotation paths](TimeTravelZF/BoundaryTIProvenanceFrozenListed.lean)
transport the source proof through the controller and handle structural
steps in the original library, tower, fixed books and matrix book.
The child proof uses the controller throughout. After structural and set
cases are eliminated, numerical witnesses still have children. Every
other remaining quoted site has no child, so the old leaf interface
applies. The conditional theorem `Registers.resolve` lists outstanding
cases in `Leaves`.

[Numerical quantifiers](TimeTravelZF/BoundaryTIProvenanceFrozenResolveNumbers.lean)
are now handled for all four sources of quoted nodes. The reply table
tests entries in order. A successful test either increases the clock
or forces a numerical departure. The numerical instance already pays
one step before entering service. The witness passes its child to the
outer scanner. The reduction works over any verified base reply table
and leaves the cases listed in `OtherCases`.

[Bank-label uniqueness](TimeTravelZF/BoundaryTISeedBankOnly.lean)
adds a bounded scan to the restart invariant. A bank label may occur
only at slot two. This converse is needed when a supply request names
an arbitrary labelled point. The scan survives both the arithmetic
cycle and ordinary tape updates. [Board handlers](TimeTravelZF/BoundaryTIProvenanceFrozenRowTable.lean)
use it to justify supply, including after a restart.

[Regularity and least witnesses](TimeTravelZF/BoundaryTIProvenanceFrozenSpecialCoverage.lean)
use the actual list of minimum requests for the input book. Every listed
site occurs in the finite search over all four sources. A regularity
call advances twice. The least-witness call charges its denial against
the packed input budget and preserves the journal using mode two.

[The combined reply table](TimeTravelZF/BoundaryTIProvenanceFrozenCombined.lean)
retains the earlier gates as each group of replies is added. The arithmetic
stock includes the matrix and the fixed books. Every terminal quotation
now enables a gate in this table. Selecting a closed book gives the
restriction rule its checked child directly.
[The resulting reduction](TimeTravelZF/BoundaryTIProvenanceFrozenResolveBooks.lean)
leaves the successor literal and the numbered specializations. It assumes
the maximum register, a failed prefix, and the absence of a departure.

Those two cases share a [certificate construction](TimeTravelZF/BoundaryTIProvenanceFrozenDynamicCert.lean).
The witness and the saved numerical parameters come from the current
instruction. Rebuilding the certificate follows the fixed formula tree,
increasing the numerical depth only under a numerical quantifier.
[The assembled table](TimeTravelZF/BoundaryTIProvenanceFrozenResolveAll.lean)
rules out every interpreter case under the preceding hypotheses and the
catalogue equality, including when the parameter list is empty.

The [initial and resumed computations](TimeTravelZF/BoundaryTIProvenanceFrozenDepartRun.lean)
both force a proper extension of the current tape. The initial extension
gives a nonempty family of legal histories. Induction supplies a maximal
member. Its [return record](TimeTravelZF/BoundaryTIProvenanceFrozenOuterReturn.lean)
resumes the computation at that same tape, contradicting maximality.
The [budget comparison](TimeTravelZF/BoundaryTIProvenanceFrozenOuterPrice.lean)
changes only the legality test and leaves the saved records intact.

## ZF and the game with zero permanent boundaries

[BoundaryBase](TimeTravelZF/BoundaryBase.lean) defines the primitive recursive
budget and schedule in `Inaccessible.Deduction.Base.data`. Its `prefixes`
is a single PRA derivation universally quantified over proof codes and
lengths. The translated game receives one more unit of budget.
`consistencyInPRA` derives the implication from one primitive recursive
stopping instance to ZF consistency. For every fixed universal prefix
and bounded matrix, `piOneInPRA` uses the same stopping instance and
allows arbitrary number parameters. Both implications are closed PRA
proofs. Neither requires arithmetic induction on histories or a soundness
assumption.

For the zero-boundary simulation, [Coverage](TimeTravelZF/BoundaryCoverage.lean)
checks in PRA that histories refer to earlier dots and that each companion
pair has a target mark. The [birth proofs](TimeTravelZF/BoundaryCoverageBirth.lean)
establish this for the opening boards and preserve it under insertion and
continued roof birth. A new roof remembers every earlier dot, so a companion
key must be its immediate predecessor. The [archive check](TimeTravelZF/BoundaryCoveragePages.lean)
recovers marks at any saved page. The [combined relation](TimeTravelZF/BoundaryCoverageRules.lean)
handles initialization, payment and both birth rules. [Copying](TimeTravelZF/BoundaryCopyMarks.lean)
preserves companion coverage because a copied history only refers to copied
dots. The [paste equation](TimeTravelZF/BoundaryPasteEquation.lean)
compares the two concrete paste operations and finishes the local simulation.

For ZF, [ZFReduction](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackZF.lean)
now supplies the PRA derivation `prefixes` for arbitrary proof codes and lengths.
Its `consistency` uses one stopping instance for `Source.sourceMoves`.
[Targets](TimeTravelZF/Targets.lean) relates this instance to legal histories,
and [Checker](TimeTravelZF/Checker.lean) identifies the conclusion with
absence of a checked ZF script deriving contradiction. The Lean proof
construction uses classical choice to extract proofs from nonempty types.
The moves themselves are given by a primitive recursive program.
[CounterPrefixReflection](TimeTravelZF/CounterPrefixReflection.lean)
constructs the PRA proof of each fixed Π₁ reflection instance from
consistency, with arbitrary number parameters. Full arithmetic reflection
and the uniform generator remain open.

## The theory at a positive boundary count

[BoundaryUniverse](TimeTravelZF/BoundaryUniverse.lean) expresses a chain
of n sets ordered by membership in the language of pure ZF. Each U is
transitive, contains an inductive set and is closed under ambient power
sets. For any a in U and any ambient relation f, there is a transitive
Q in U collecting a witness for every x in a having an f-witness in U.
The same Q must work for all such x. The Lean theorems verify scope and
the meaning of the formula. Its comparison with the usual inaccessible
cardinal formulation under Choice has not been formalized.

[BoundaryTheory](TimeTravelZF/BoundaryTheory.lean) adds the chain as a
closed assumption in the initial script context. All script rules and ZF
schemas are unchanged. [BoundaryTheoryStack](TimeTravelZF/BoundaryTheoryStack.lean)
derives success of the corresponding stack run inside PRA for both a
refutation and a proof of a specified conclusion.
[BoundaryTheoryReflection](TimeTravelZF/BoundaryTheoryReflection.lean)
verifies the meaning of the reflection formula for every finite tuple of
parameters. The zero case specializes to the ZF results above. Translating
the extra assumption into a strategy for positive n remains open.

[BoundaryTheoryPrograms](TimeTravelZF/BoundaryTheoryPrograms.lean) checks
the compiler output inside PRA for both kinds of script. The
[root equations](TimeTravelZF/BoundaryTheoryQuote.lean) identify the
surviving assumption with the translation of the universe chain.

Why does a power set computed below a boundary include ambient subsets?
For a roof U assume that each raw a below U has an intermediate roof
b with a below b and b below U. [BoundaryScreen](TimeTravelZF/BoundaryScreen.lean)
uses insertion below U to collect the raw subsets of a in b. For any
interpreted subset X, separation on a gives a representative in b by
keeping the raw members of a that belong to X under the interpretation.
[BoundaryPower](TimeTravelZF/BoundaryPower.lean) applies this argument
without restricting X. [BoundaryFullPower](TimeTravelZF/BoundaryFullPower.lean)
transports the conclusion to arbitrary representatives of a. These
are auxiliary derivations conditional on the roof hypotheses.

For Collection, the graph can be outside the universe. The
[lookup proof](TimeTravelZF/BoundaryLookup.lean) replaces the input and
an eligible output by equivalent representatives. The raw collection
test then gives some output in the chosen roof. It need not be the
original output. [BoundaryUniverseProof](TimeTravelZF/BoundaryUniverseProof.lean)
derives the interpreted tower from the raw tests, the banks and the
roof relations. [BoundaryTheoryCut](TimeTravelZF/BoundaryTheoryCut.lean)
combines this derivation with any checked script in the auxiliary calculus.

[BoundaryCutCheck](TimeTravelZF/BoundaryCutCheck.lean) verifies the two
primitive recursive cut programs inside PRA. The left premise is a
compiled script. The right premise is the fixed tower proof, checked
at depth zero in [BoundaryBook](TimeTravelZF/BoundaryBook.lean).
For a proof of a conclusion, the denial stays in the final context.
[BoundaryCutDispatch](TimeTravelZF/BoundaryCutDispatch.lean) recovers
the two checked children of each cut, checks the contexts of weakening
steps and identifies the fixed proof by its exact lowered address.
It also verifies coverage of its arithmetic leaves.

[BoundaryBookReplay](TimeTravelZF/BoundaryBookReplay.lean) extends the
replay checker to the reachable instructions of the fixed tower proof.
Each path determines a checked subtree, its exact context and both binder
depths. [BoundaryBookSites](TimeTravelZF/BoundaryBookSites.lean) proves
the width bound at each site and accounts for arithmetic leaves in that
subtree.

## Opening the game with permanent boundaries

[BoundaryPositiveOpening](TimeTravelZF/BoundaryPositiveOpening.lean)
proves in PRA that the initial draw creates two roofs of any permitted
level for one charge. Their slots are k and k+1 when there are k
permanent boundaries. At level zero both lie below every boundary.
[BoundaryPermanent](TimeTravelZF/BoundaryPermanent.lean) checks that
the copying program fixes permanent slots and shifts ordinary ones.

For a boundary in slot j, its level is j+1. A roof at level j can
therefore cover a supplied input of level at most j while remaining
below that boundary. [BoundaryLocalRoof](TimeTravelZF/BoundaryLocalRoof.lean)
derives this move in PRA given the input bound and a positive counter.
The replay invariant must still supply those premises, handle the bank
and collection requests, and prove legality for all prefix lengths.

[BoundaryCollectionBatch](TimeTravelZF/BoundaryCollectionBatch.lean)
checks the four roofs of §5.4. One draw saves all four pages and creates
both companion pairs. The first roof remembers the entire earlier board,
so the graph parameter can have arbitrary level.
[BoundaryFreshReturn](TimeTravelZF/BoundaryFreshReturn.lean) verifies
the marker draw and the ensuing travel for a full-credit key. The
guard proof uses the actual archived pivot and marker history. The
resulting board is the output of the game's paste program.

`Merge.secondInPRA` adds the geometry of the second collection return.
Given the companion mark, payment and local position hypotheses, the
left witness lies below the copied roof. The lower input agrees with its
copy by the lower link and the graph by its saved slot, at any height.
This local statement still needs the first return to supply its premises.

`Merge.receiveInPRA` reads the copied roof at that same destination.
It keeps the level, flag and timestamp, reduces full credit to the
predecessor of the budget and translates the saved slot. The bridge
connects the left witness to this roof without identifying the witness
with its right copy.

`Merge.routeInPRA` checks four consecutive moves from a state with
two remaining draw units or more. It draws four roofs, returns with
the third and fourth, draws a fresh marker and returns with the first
two. The first return restores the draw budget of the page saved just
before the fourth roof. Its first pair retains full credit and its mark.

`Merge.carriedInPRA` checks the two returns and intervening draw after
a paste. It assumes the marked pair and saved index before copying,
the current archive lookup, matching time, positive cap bounded by both
credits, positive budget and the pasted state. It derives the travel
guards by shifting both ends of the mark and the saved index together.
General challenge replay must still supply these premises, transport
the formula and denial and establish the required order relations.

`Merge.challengeInPRA` now derives the order and agreement conclusions
for the same moves and final state as the positive collection challenge.
The incoming input is below the restored key by the domain link and
transitivity. A graph at a different position follows the archived
alignment, the saved parameter link and the copied alignment. The
witness keeps its level even at a permanent boundary. This uses the
current marked pair, archive lookup, credit, time and identification
conditions, the two saved parameter slots, position bounds, the input
edge and level bounds on the archived domain and incoming witness.
The compiler must supply these data and move the formula and denial.

`Merge.Reserve` packages the third and fourth roofs, their shared
credit, timestamps, archive entry, companion mark and current domain
and graph positions into a quantifier-free invariant. The initial batch
establishes it. A paid roof batch of each fixed positive length preserves
it. Travel restores a pair from the left or carries the current pair on
the right. The copied credit is the minimum of its old value and the
trip cap, including when the old value is smaller. A key with credit
at least H+1 preserves a lower bound H if the previous bound covers H.

`consumeInPRA` derives the challenge checks from this invariant, a
positive lower bound, the initial domain and parameter conditions,
a successful replay state and the incoming input and witness data.
Global replay must still schedule the moves, establish the credit bounds
and transport the formula value and denial.

`Merge.Reserve.History.segmentInPRA` checks a collection segment of
arbitrary coded length. Row zero records the four-roof batch on a
successful incoming tape. Each next row specifies a single planned
birth, a descent checked by the physical program, or travel carrying
the reserved pair on the right. The primitive recursive test checks
the move data and new registers. Quantifier-free induction proves the
reserve invariant and replay equation for every row. Dropping the last
J−i moves from row J recovers row i with the exact size difference.

Under the final input, witness and grade conditions the same derivation
gives both returns and their geometry. The initial tape, table and
local transition checks remain compiler obligations. This covers a
segment with the indicated moves. It leaves arbitrary batches, changes
of tracked side, formula transport and global replay open.

`Merge.Reserve.History.Generate` constructs the table by primitive
recursion from a packet and a policy. The policy reads the index,
current registers and packet. It returns an opcode, a proposed grade
for travel and the command data. The generator computes the destination
registers and the tape. Its tape program is independent of the horizon.

`runInPRA` proves prefix legality and exact agreement from the initial
conditions and the policy guards. `closePairInPRA` also gives the
response under the incoming challenge conditions. `replayInPRA` derives
the guard checks by quantifier-free induction using a supplied local
rule and its initial invariant. The rule only needs to act on reached
states strictly before the horizon. A concrete compiler policy from
proof codes and the proof of its rule remain open.

The command compiler fills in the physical draw, reset and travel records
from shorter requests. For a reachable higher-roof witness instruction,
`Command.Located.step` follows the supplied path, reads both variable indices
from its address and verifies the draw and child proof in PRA. The new roof
lies between the input and the boundary on the generated board. The proof
also checks all three variable lookups after extending the environment.
This is a local rule. It assumes branch selection, available credit, the
bindings and their board bounds.

`Command.Selector.execute` removes the separate branch-selection and
binding premises for a higher-roof instruction. A finite table contains
exactly the paths to those witnesses in the lowered tower proof. The
runtime program tests the address against this table and delegates misses
to a supplied continuation. The scope proof propagates the bounds through
all seven path constructors. Given sufficient frame length, both reads
are defined and the extended frame satisfies the child width check.
The current address, frame length, credit and geometric bounds still
have to be maintained by the enclosing strategy.

The local witness driver can now inspect the actual counter.
`Selector.run` proves that a paid draw consumes one credit and preserves
the eligibility of both the input and the fresh roof. The region condition
uses a level bound, which survives a debit, an appended dot and both sides
of a time-travel merge. `Selector.fundedStep` checks the draw or descent
according to the counter. With no pin, `Selector.firstStep` uses the
reserve key for a legal descent. `Selector.retry` verifies the resulting
budget, pin and preserved geometric condition. Later descents require an
edge below the existing pin. The enclosing strategy must provide that
edge and retain the pending instruction across a reset.

Section 6 uses separate control arguments for ordinary instructions and
regularity. The zero-counter branch above is an auxiliary construction.
The ordinary interpreter uses an unset pointer and an allowance of
`5 + 4h`. `Ordinary.execute` uses address zero for the progress draw,
then a reachable roof witness. It verifies both moves and the child
allowance given the cursor transitions, frame bound, geometric condition
and a strict decrease of instruction height. The seed allowance follows
when startup uses at most five units of the budget `10 + 4h + G`.

`Regularity.beginSearch` descends to the supplied candidate.
`Regularity.resume` handles a challenge with the archived and incoming
representatives in corresponding history slots. The incoming strict edge
crosses the parameter link in the merged graph, so the copied challenger
is below the restored pin. The proof verifies the trip and descent on the
generated history and recovers a full counter and the new pin. The
caller must still produce the challenge evidence and commands from
the logical records, including the membership of the next candidate
in the search domain.

`Regularity.restart` allows history outputs to differ from the two
parameter representatives. The proof follows three links in the closed
equality graph, then transports the strict edge to the restored pin.
The resulting board after descent preserves the pasted dots and graph.
For a roof domain both the ordinary and permanent cases give the
membership test. For a sealed member, `Restart.sealedMember` preserves
the stored page check, transports both history reads and changes the
domain representative. The supporting roof can have zero credit.
Primitive recursive checks for agreement and the seal fields have
both introduction and elimination proofs.

The frozen formula checker is still a parameter. The seal check reads
the insert label on the saved page. Relating that label to every live
representative requires birth coherence along the history. The row
and bank cases and the construction of the complete logical record
from the source proof remain open.

### Why does an identified insert keep its original label?

The equality graph can identify two copies whose credits and histories
have changed. The PRA proof in `BoundaryIdentityOpening` and its imports
tracks the level, flag and birth time of ordinary dots. A permanent
boundary carries its own index. Each history must send every position
on the saved page to a position of the same kind and data on the live
board. This condition also applies on archived pages.

`Identity.travel` preserves these checks through a trip, including both
families of new identifications. `Identity.sameLabel` transports a label
lookup between identified inserts. `Identity.initial` and `twoRoofs`
establish the checks at the opening. `Identity.checkedInPRA` takes a
coherent input board and archive, performs four setup births and proves
the checks at the end of any accepted command prefix by quantifier-free
induction. Establishing acceptance for the compiler and connecting its
input to this opening still require separate proofs.

### Can the live representative be a permanent boundary?

`Identity.recoverInPRA` rules this out. Given a checked board and a
successful regularity seal check, the saved insert maps through the
supporting roof's history and then through the equality graph to the
live representative. An insert carries a positive first coordinate,
whereas a permanent boundary carries zero. The live record therefore
exists. Its level, insert flag and birth time agree with the saved
record. The proof retrieves the saved label at the live birth time
while leaving credit and private history unconstrained. This transports
a lookup in the supplied table. The compiler still has to provide
the table and the seal.

### How do command checks give a stopping instance?

For each boundary count, `Launch.root` packs two opening roofs and a
bank insertion in one draw. It uses the roof positions as the domain
and graph parameters and retains the script code as data. The opening
also works at zero boundaries.
`incomingRoot` proves the replay equation and both bounds. `validRoot`
supplies the identity invariant. Four further roofs form one draw.

The schedule emits the first draw directly. At time one it takes the
newest move from the seed tape. At time i+2 it takes the newest move
from command row i+1. Quantifier-free induction identifies the stopping
history of length i+2 with the tape of row i whenever the first i
commands pass. The proof covers all three move kinds. The actual budget
for fuel c is c+3. The stopping interface takes its predecessor c+2.

`Launch.reductionInPRA` proves the closed implication from one stopping
instance and `commandSentence` to `Theory.consistency k`. The latter
premise says every script accepted by `Theory.refute k` passes every
finite command check. Its matrix is quantifier-free. The policy and
fuel program are parameters. `Launch.certify` reduces this premise to
a proof about certified lowered trees. Constructing the policy and
proving those checks for the full source calculus remain open.

### What does the initial cut have available?

`SourceBudget.startInPRA` reads a checked refutation. For zero boundaries
it uses the lowered script directly. For k+1 boundaries it inserts the
cut against the fixed tower proof and checks the resulting tree.
The fuel program computes ten plus four times the scanned tree depth
plus the scanned demand. These bounds concern the encoded tree.
Additional instructions and special records can require further bounds.

`SourceBudget.firstPlay` proves legality through the first three moves
of the stopping schedule for any continuation. The third move is a
progress draw. It leaves the marked seed pair in place.
`SourceBudget.splitInPRA` checks the left weakening at its saved page
and the right tower proof on the live board, with the required child
fuel and a bound on the cut grade from the reserve credit.
This establishes syntax, geometry of the marked pair and resources.
The logical interpretation of the boundary hypothesis on the saved
page, the continuation and later command checks remain open.

### How does a later cut save a callable pair?

Two singleton draws do not mark the second roof as the companion of
the first. The command compiler now accepts `askPair a` for a permitted
level a. It emits a single physical draw containing both roofs.
The draw selector uses zero for a singleton and one for a pair.
`ChoiceBatch.createInPRA` proves that one unit of fuel pays for the
batch. The marker records the page after the first birth. Its history
points back to the key, and the saved pivot has full credit.

`ChoiceBatch.prepareInPRA` handles a progress draw followed by a pair
at level zero. Given the two commands and a funded cut, it proves
the resource bounds for the positive child on the saved page and
the negative child on the live board. Both commands pass the checker.
The original reserve remains in place. A separate record tracks the
new pair across draws and on either side of a paste.

`ChoiceBatch.callInPRA` uses such a record to check a requested trip,
restore the saved controls and bound the credit cap. The parameter
lemma follows matching history slots through the paste. The caller
still has to supply the command, the argument and sufficient credit,
including the comparison with the reserve grade. The logical values
and selection of commands throughout the proof remain open.

### Where is the bank at the first cut?

When k is positive, a roof at level k lies too high to put the bank
above it and still below every permanent boundary. The opening draw
therefore places X and W at level zero and inserts I above W. Their
slots are k, k+1 and k+2. The later four reserve roofs stay at level k.

`BankSeed.bothInPRA` proves X < W < I on both the saved page and the
live board, with I inside every permanent boundary and the boundaries
in order. It also checks the length of the label table against the archive
and the bank label at birth index 2. At k = 0 the boundary conditions
are vacuous. `BankSeed.cutInPRA` combines these facts with the source
split for a checked refutation at k+1 boundaries. The logical realization
of the bank's collection and roof obligations remains open.

### Can an arbitrary numeral be drawn with one unit of fuel?

`Numerals.supplyInPRA` quantifies over the input and the requested
index i at the first live cut board. It reuses the primitive recursive
insert program with the full board width, including permanent slots.
The first base is X. Each later base is the last slot just created.
The batch for index zero contains one insert.

Quantifier-free induction proves that the fold succeeds and computes
the new width. A second induction keeps W a roof above the current
endpoint. The proof uses the game's filter of roofs above the base,
so it works for every boundary count. The whole batch costs one draw.
This proves legality and the endpoint bound.

### Can a later request recover a shorter row on that board?

`Numerals.Prefix.suppliedInPRA` adds a universally quantified position i
to the requested index j. The first insert survives even when j is zero.
Whenever i < j, the final board retains the link from i to i+1 and a
direct edge from i to j. Each link includes the inserted record, its
row label and the preceding board at the very same archive index.
The label table grows by primitive recursion alongside the batch.

The proof retains W < I, the original bank record, its label and its
birth page. Graph closure then gives the edge from j to I.

### How does the ZF membership checker read the new board?

`Check.view` keeps all slot numbers and the physical graph. It projects
an ordinary record to the fields following its level and presents each
permanent slot as a roof. The projection is used for the row and bank
tests only. Level-sensitive moves still run on the original board.

`Check.checkedInPRA` combines the legal batch with the original ZF tests
for labels, consecutive edges, and membership payloads. It proves that
the endpoint represents a member of the bank with the requested index j.
For i < j, the selected suffix represents a member of row j with index i.
The old extraction programs return the corresponding row witnesses,
including the strict bound in the second case. The proof also preserves
the board and archive identity checks through the variable-length batch.

`Check.chooseLower` works for any accepted row on a physically closed
board with a reflexive equality graph. The actual cut board satisfies
these assumptions after the draw. The command selector and its general
replay proof still need to use these witnesses.

### Can the generated strategy play a whole numeral batch?

`Numerals.Batch` adds a branch to the command interpreter. A zero
tag delegates the ticket to the original interpreter. A positive tag
specifies a base and a numeral index. The guard checks available fuel
and the base position. The interpreter computes the batch and the next
registers. Quantifier-free induction preserves the two reserve roofs,
their credit, the remembered parameters, and the archive identity checks.

`Batch.acceptedInPRA` proves legality from a passing command prefix.
`Batch.reductionInPRA` gives the corresponding consistency implication
conditional on command success and the stopping instance.

`Batch.Opening.playedInPRA` verifies a concrete four-move prefix for
every input and every primitive recursive choice of index from it.
After the bank and reserve draws, the policy draws the leading roof
and requests the row. Its tape and registers agree with those used for
the membership tests. This opening exercises the interpreter. A general
deduction still needs a policy that recognizes when a bank request is
required and establishes command success through all later moves.

### Reading the bank supply instruction

How does the machine choose a batch when a proof asks for a row?
`BoundarySupplySite` reads the bank slot and numerical expression from the
quoted instruction. It searches the source context for the bank, takes the
corresponding token and evaluates the expression in the current environment.
`BoundarySupplyTree` checks a single reply tree against the projected board,
including the context, membership, slot and graph checks.
`BoundarySupplyRun` proves the command step for any active state satisfying
the physical and source premises.

At the opening cut the board supplies the physical premises.
`Supply.playedInPRA` isolates the address, token and object lookup required
of the source. For the left premise used by `withRow` with bank variable
zero, `Supply.Leaf.leafInPRA` proves the four-move prefix and reply in PRA
for every input. Its readers install the leaf address and extend the supplied
environment and entry list. The search skips the negated supply formula and
takes the following bank even if another bank occurs later. The syntax check
`Leaf.valid` requires the expression to fit the numerical scope.
General traversal must still produce the appropriate readers at each reachable
instruction and pass the reply to the continuation.

### Which saved page does the receiver use?

A return can read an older board. The local row proofs now work for any
archive, and the supply command uses the projected history of its actual
destination. `pageSlot` and `pageSize` preserve page indices and length.
Each projected page uses the same dot and graph representation as the live
board. The earlier row-only tests specialize the archive to zero.

`Delivery.returnInPRA` locates the negated supply formula in the quoted
leaf context. Given the pre-draw context checks, it applies the receiver
selected there to the issued proof tree. The receiver pointer determines
the saved formula, environment and destination in the ZF checker. The
copied tree passes the context, inspection, ledger and geometry checks.
The supply step establishes `Color.Checked.state` and the projected return
preserves it. General replay still needs to construct the incoming
source context and relate this projected return
to a legal physical trip with permanent boundaries.

### Why does the projected archive pass the board checks?

The boundary identity check compares level, flag and birth time for
ordinary records. Projecting equal identities preserves the flag and
time used by the ZF checker. A permanent slot projects to a roof with
time zero and empty history. Its time points to a real page because
the aligned bank label at slot two forces the archive to be nonempty.
For ordinary slots, `Projection.fromRecord` looks up the page at the
original birth time and checks every history entry there.

`Projection.checked` applies the argument to the live board and every
saved board, then uses reflexivity of the final saturated diagram.
It works for any aligned numeral batch, including a request for zero.

### Does the receiver remain available throughout the draw?

The physical archive grows by one page per insertion. The source log
indexes denials and stays fixed during these insertions. The supply and
return statements quantify over that log independently of the page list.

`Preserve.birth` keeps old dot slots, old page references and bounded
equality edges through an insertion and its graph closure. These facts
let the existing ZF proof-tree checker carry all source rows forward.
`Preserve.pay` handles the credit deduction. `Preserve.all` uses
quantifier-free induction in PRA on the batch index, starting with the
first insertion. Thus `Delivery.returnInPRA` only needs the source
context at entry to the command.

### Can the same receiver trigger a physical return?

The ZF companion test does not record whether the two roofs were born
in the same batch. The physical machine keeps a mark for this purpose.
`Physical.registered` uses the key, marker and pivot in the selected
receiver's annotation to look up a marked physical pair and its saved
page. `Physical.all` proves by quantifier-free induction that the entire
registration survives the draw. `Physical.funded` obtains the key credit
from the incoming source proof.

`Physical.finishInPRA` schedules the bank instruction followed by a trip
using the receiver at the head of the proof list. Given the incoming
context and registration, it proves that the physical travel program
succeeds and that the projected checker accepts the copied proof.
The grade bounds then give legality through move five. The theorem
requires the compiler to supply this context, registration and grade.

### Can we reuse every edge of the projected return?

`BridgeExample.discrepancy` checks a counterexample by kernel reduction.
With one permanent boundary, draw two roofs at level zero in one batch.
Both travel guards accept the return to the first roof. In the ZF paste
every saved slot gets a bridge to the copied marker, including the
permanent slot. The boundary game excludes that bridge by level.
After closure the copied marker has a strict self-edge in the ZF paste
at slot 4. Its physical counterpart at slot 3 has none. Even queries
with ordinary endpoints can therefore disagree. Subsequent replay
needs physical witnesses for the graph edges it uses, including the
level conditions for bridges before closure.

### Which edges survive a physical return?

The saved and copied diagrams retain their internal edges. A bridge between
them needs a level bound. The registered pivot and marker have the same
level, so the pivot can reach the copied marker. The numeral row starts
above the permanent slots and shifts by the number of ordinary saved dots.
Its labels and consecutive strict edges give a fresh trace on the destination
board. The strengthened `Physical.finishInPRA` reads the bank reply and
each earlier numeral from this trace under the existing scheduling premises.
Transferring the rest of the proof tree remains open.

### Does the rebuilt bank proof carry the right argument?

For a bank leaf, `Paste.frame` maps the object slots and retains the numerical
bindings. The copied bank token records the image of the supporting owner.
The edge used for membership points to the image of the representative in
the frame. These addresses can differ. The destination proof now passes
the context, ledger, inspection and geometry checks on the physical board.
`Paste.again` preserves the supporting data for a further paste.

The opening owner is ordinary and stays ordinary. Consequently the rebuilt
argument agrees with `sendCode` at the ordinary saved count, including both
copies of the numeral trace. `Physical.finishInPRA` includes this equality.
Using the argument at the receiver still requires relating this displacement
and the copied environment to the receiver's actual continuation.

### How can the receiver use a different representative?

The saved parameter and its current instance occupy corresponding history
slots. On each side the slot may name a different representative of the
same point. The parameter path in the pasted diagram identifies the copied
representative with the one in the saved frame. Identity coherence preserves
the bank label along this path. Saturation transports the strict edge to
the saved representative. The proof can therefore be rebuilt directly in
the receiver's frame while keeping the copied owner in the evidence.

`Physical.receptionInPRA` verifies this step for the scheduled opening.
The primitive recursive program `Paste.sendAt` reads the receiver's marker,
looks up its saved board and uses the ordinary count as displacement.
The resulting argument passes the context check for the source formula,
and the rebuilt tree passes the ledger, inspection and geometry checks.
The theorem assumes the opening context, registration and grade bounds,
the source formula shape and numerical agreement, and matching parameter
reads in the two input histories. Deriving these conditions throughout
source traversal and validating the remaining context are open.

### Which input matches follow from the proof certificate?

`Physical.sourceCallInPRA` removes the separate numerical and history
premises from this opening. It allows the receiver's numerical expression
to be a variable code in PRA. The remaining shape hypothesis identifies
the source as a supply formula with a specified object slot and expression.

The comparison under the existential binder reads the bank one slot
past the bound witness. The scope check shows that this slot exists.
The receiver's saved history selects the image of the same parameter,
and its recorded length bounds the parameter by the pivot. Both directions
of point equality come from the object comparison. Thus the parameter
link can be used directly without assuming a reflexive edge on the saved
page. The numerical comparison closes the row formula under the binder
and reads its value in the resumed frame. The same context, registration
and grade premises as in the opening theorem remain.

### Can the opening receiver choose its own address and grade?

`Physical.Opening.checkedInPRA` now takes a single checked input context.
It covers the bank leaf at the opening reserve. The recursive signature
recovers the existential, conjunction, membership and row constructors.
Reading the occurrence comparison at depth one fixes both uses of the
bound object and identifies the free bank index by predecessor. This
determines the receiver formula and its numerical expression.

The denial program reads the current reserve key and marker. Its checked
payload identifies the receiver's two dots. The length of the key history
recovers the pivot. The scheduler invariant then supplies registration.
The grade program reads the grade of the receiver's source formula.
The initial grade equals the available credit, and the checked denial
pays for the successor of the computed grade. The numeral batch leaves
the grade unchanged. This proves legality through the return and checks
the supplied argument in the resumed frame. Construction of the input
context from a derivation and continued execution remain open.

### Ordinary cut records on physical pages

The saved board now retains its controls. The local fuel test reads the
actual remaining fuel, and PRA identifies the compiler's doubled height
allowance with the return test's 5 + 4h. The record takes its table as
an argument and specializes definitionally to the old ZF record there.

`Birth.transitionInPRA` verifies the draw and pair instructions at a
funded cut of the finite-boundary source table. It extends the checked
prefix and supplies the saved left record, live marker, right address
and right funding. For a positive number of boundaries,
`Birth.initialInPRA` constructs the corresponding record and live marker
for the initial reserve directly from the contradiction check. This uses
the extra outer cut in the actual compiled program. The propagation of
these records through the logical environment and subsequent calls is open.

### Ordinary call annotations

`OrdinaryCall.launchInPRA` appends the initial reference and verifies
the saved record, physical payload, source, frame and object rows.
It works for arbitrary supplied dependency data. Their recursive
correctness is a separate obligation. `issuePair` covers later fresh
pairs under diagonal equality and a bound on the captured objects.
The proof keeps the order and multiplicity of the object slots.

The resulting assertion specializes to `Track.holds` on the ZF table.
It survives log extension, projected draws and projected copies under
the proved grade bound. These last two operations are on the abstract
travel state. Physical replay and the recursive context check remain open.

### Two calls on one physical board

`OrdinaryCall.coexistInPRA` follows a progress draw and a marked pair
through the actual registers. From a funded cut, the prescribed commands,
a checked current prefix, bounded objects and a prior ordinary call,
PRA proves the longer prefix passes. The new call and the old one both
refer to the same extended log. The new marker's diagonal equality
comes from the physical graph closure. The older call keeps its object
images through the debits, draws and log extension. Verifying the supplied
dependencies recursively and returning through a physical paste remain open.

### Ordinary physical returns

`OrdinaryCall.returnCheckInPRA` matches the live marker and archived
page to the annotation by uniqueness of lookup. It derives the required
credit, checks the travel command, and recovers both local and global
fuel bounds. Each saved object is identified in both directions with its
physical image. The image uses the boundary-sensitive shift. The board
graph need only supply these edges.

`roundTripInPRA` starts with a funded cut, a bounded object environment
and a checked current prefix. Given the progress draw, pair and return
commands and the grade inequality, it constructs the registration and
proves that the prefix extends through the return to the left premise
at the successor address. The saved zero pointer comes from the cut.
Separate preservation lemmas cover intervening draws, pairs and log
extensions. Selecting commands recursively, justifying the proof
dependencies and maintaining calls through nested travel remain open.

### Passing a lower-ranked call through a physical return

`Copy.doubleCallInPRA` starts with two registered ordinary calls in a
common log and a checked current prefix. The first rank must fit the
current grade and strictly exceed the second rank. Given the two
computed commands, both returns pass and recover their respective
saved premises and object rows. The first return supplies the grade
and credit bound for the second.

`copyCode k` computes the second packet from the two original packets.
It subtracts the permanent boundary count from the projected page
width. It translates history values and object images while keeping
the history positions, page, source and reference fixed. Exact object
selection reduces the equality test on copied objects to reflexivity.
This covers right-hand transport. Restoring recursive dependencies from
the saved side and generating arbitrary command sequences remain open.

### Restoring an earlier ordinary dependency

`Saved.capture` saves an older call on the intermediate board of a cut.
The pivot stamp plus one gives the marker's archive index. This identifies
the actual physical page, including its levels and companion relation.
The dependency's reference is strictly earlier than the parent's.

`Saved.Pages.keepInPRA` uses quantifier-free induction to preserve each
archived slot through an arbitrary checked interval. `Saved.replayInPRA`
recovers a saved call when its parent returns, provided the two relevant
log entries persist and the parent's stamps are consecutive. The child
keeps its credit and object positions. The recursive check on all log
entries and arbitrary compiler traversal remain open.

### Checking lists of ordinary dependencies

A primitive recursive test checks each saved call against its physical archive
and logical ledger. The object-level proofs preserve the whole list through
a checked interval, insert a call at a funded cut and restore a selected
entry on a return. The restored call has a strictly earlier ledger reference.
For a positive tower, a checked contradiction initializes this invariant
with an empty dependency list. The initial reference still takes auxiliary
metadata as inputs. Completeness of the list for logical requests remains open.

### Relating a logical request to a physical return

The logical ledger now preserves the original reference bound on lookup.
The root initializes it for the actual singleton base context and supplies
the negative assumption in the book context. The existential base hypothesis
needs no negative link. Its zero entry serves only the link check.

For a funded cut whose context starts with a saved denial, the registered
physical row agrees with the first syntactic match in all three lists of
values, annotations and references, even if the tail repeats that formula.
Dispatch uses this same match and recovers the child's earlier context.
An arbitrary request still requires a matching physical row. Preserving
coverage through the other proof rules and validating positive data remain open.

### Reading the entire saved call from a request

Three primitive recursive checks use one list of physical indices for the
payload, annotation and reference arrays. At each negative formula they
check the same parent number, formula and saved row. From this coverage
condition, a request for any negative member retrieves its row and all
nine other fields without a separate slot premise. The return theorem
still requires the return command and sufficient grade.

Coverage holds at the initial positive tower call. It survives extension
of the physical list and restriction to a subcontext. Insertion at a
funded cut requires coverage of the tail at the new parent number.
Constructing such tails from active calls and restoring the child's own
coverage recursively remain open.

### Preserving coverage on return

A separate list stores the slot indices for every logged call. Each
logical record supplies the context and all three arrays to be checked
against those indices. Extending either list preserves prior records.
The initial positive tower call satisfies this invariant. A permitted
return now restores the invariant for the selected child, without
a separate premise for the child's own dependencies.

The earlier cut lemma alone cannot handle a negative tail. Checked
entries in the old list have parent numbers strictly below the length
of the log, whereas a new parent receives that length. Fresh captures
for the tail must be checked against the extended log.

### Capturing an entire context at one cut

The staging test accepts either a previously checked row or a live call
with the future parent number and consecutive timestamps. Starting from
the directory invariant, collect each active negative entry, preserving
the indices of earlier entries. Nonnegative entries require no denial
row. Restriction reindexes the arrays and their common index list together.

A single funded draw and pair now checks the whole staged list. Old rows
keep their physical pages. Each active row acquires the same new parent
page. The resulting state satisfies the directory invariant used by
the return theorem. Supplying the active calls and positive evidence
from the source traversal, and generating the commands, remain open.

### Carrying active calls across a cut or return

An active list records calls on the current board separately from the
archive. An in-range index suffices to collect a call for the next cut.
The cut preserves every active entry. On an ordinary return whose rank
covers the common bound, a primitive recursive map copies the entire
list. The proof checks the copied note, payload, object images, credit
and histories at each position. The same return restores a requested
child and its directory when the request, grade and command checks hold.

The positive tower root initializes this list and the denial in the
book context. Its existential hypothesis still uses a dummy entry for
the negative-link check. Producing positive witnesses, choosing which
calls to carry at each rank and generating the traversal remain open.

### Opening the boundary hypothesis

For k+1 boundaries the selected object is slot k, including slot zero
when k is zero. Both the saved singleton and the live book context
now carry the same tagged existential value with a supplied body.
The live lookup skips the denial of the translated assumption.
The existing witness instruction binds the object and prepends its body.
Reading slot zero of the extended frame recovers k.

The proof identifies instruction 6 at the root of the actual lowered
book. It checks the next progress draw, child placement and funding,
and retains the initial call in the active and staged lists.
The theorem holds for an arbitrary body. It does not establish its
semantic validity. The node evidence and the two local services for
roofs and collection still need to be constructed.

### The first cut after the object witness

The first child of the lowered witness is a cut. Lifting the two closed
formulas fixes them, so the earlier staged context fits this actual cut.
A progress draw followed by a marked pair checks all staged entries,
including the original negative assumption in the second position.
The lookup recovers the original payload, annotation and reference.
The active list is also preserved on the live side.

For k+1 boundaries the driver passes the first four commands and
the stopping reduction checks the corresponding six moves. Its tail
is still arbitrary. This prefix result does not require validity of the
as yet unspecified positive body.

### Drawing at a permanent boundary

At a reachable higher-witness instruction, the selector reads the slot
from the current object environment. With fuel and an input inside that
slot, the draw produces a fresh roof above the input and below the slot.
The saved calls, directory and active pool survive the draw. The child
environment binds the new point at zero and retains both old arguments.
`RoofStep.invokeInPRA` combines these facts for book k on the board with
k+1 boundaries. Reachability of the instruction is a syntactic parameter.
The caller still has to establish the cursor, environment and fuel premises.

### What does the witness instruction return?

The answer contains the fresh point, two path witnesses and the singleton
roof record. Its tree is usable on the projected successor board.
`RoofStep.serveInPRA` also checks the physical roof flag and both edges
at the indices of the extended frame, assuming the object program reads
the original frame. This handles the local witness. A general return to
an archived receiver still needs the copy and ledger invariants.

### Can the pre-draw caller receive the answer?

`RoofStep.serviceInPRA` takes the checked context before the draw and
a position shared by the negative formula and its saved certificate.
The proof carries those rows through debit and birth, obtains the fresh
flag from the projected ordinary record, and checks the singleton roof
argument against the new width. The copy to the receiver's logical
destination preserves usability, inspection, board, ledger and geometry
checks. The physical transition to that destination and production of
the pre-draw premises by the full compiler remain separate obligations.

### Where does the physical return put the witness?

`RoofStep.executeInPRA` checks two commands from a reachable witness
site given the runtime premises, including registration, the next trip
command, its grade bound and the receiver's source shape. The draw
makes the witness ordinary, so the physical shift adds the saved
board's ordinary count to both the existential witness and the sole
entry in the roof record. The receiver's credit follows from the checked
context. The second command lands on the actual merged board. Its
projected flag and diagonal yield a new admitted certificate in the
resumed frame, with the exact argument emitted by the send program.
The source and current variable indices may differ. The transferred
order edges and the compiler's production of the premises still need
separate verification.

### Do both order edges survive the trip?

`RoofStep.replayInPRA` proves the two edges and the roof flag in the
extended frame on the actual return board. It opens the two formulas
under the same binder and reads the free endpoints from opposite sides
of the two precedence atoms. The scope check supplies each history
index. The proof follows the saved-to-live link and the equality in the
incoming diagram in the appropriate direction for each edge. It uses
no hypothesis that the two indices or their values are distinct.
The runtime conditions include the source formula shape, the command
and grade for the trip, and the pre-draw context and registration.

### Which instruction actually supplies the pair?

The witness and the negative caller lie on opposite sides of a cut.
The witness context alone need not contain the caller. In the original
lowering of `withHigher`, the left child of the outer cut is an
instance instruction. Its head formula is the conjunction of the input
order assertion and the negative higher formula. The checked second
component therefore supplies the caller without searching the witness
context. The relative paths to the instance, witness, sibling and
continuation are verified directly on the erased derivation.

`Higher.instanceInPRA` takes checked rows at that instance, extracts
the right child and verifies both moves using a primitive recursive
dispatcher. The reader must supply the boundary first and the pair
certificate second. Registration, source shape, scope, funding and
the grade bound remain explicit. A compiler must select the correct
permanent service and establish these premises on the dynamic path.

### How is the caller retained across the draw?

`Higher.Control.legalInPRA` uses a primitive recursive control stream.
A scan event contains the frame, boundary index, proof array and
continuation data. One recursion step changes only the phase, so the
trip reads the same proof array even though the physical registers have
changed. The next step calls the continuation on the retained data.
Other phases dispatch to the ordinary driver.

Quantifier-free induction recovers the current configuration from
checked prefixes at the budgeted root. The draw preserves the grade.
Both legal lengths and the new configuration follow from the single
pre-draw event and its local hypotheses. The compiler still has to
generate that event and establish its local hypotheses.

### Which active call pays for the return?

`Higher.Control.poolInPRA` uses an active row whose packet equals
the pointer extracted from the pair's right child. The row determines
the saved formula and registration. Its rank bound, together with the
current grade bound, pays for the return. The proof also recovers the
saved continuation's budget and carries a separate pool of lower ranked
calls through both moves. It does not require the selected call to
survive its own return. Finding the matching row remains a compiler
obligation.

### Opening a returned witness

The receiver must use the point sent across the copy. `childInPRA` proves
that the first field of the received value is the image of the new point.
It opens the existential and both pairs under one extended environment,
obtaining the upper edge, the roof and the lower edge in the quoted order
of the continuation. All five checks, including the physical certificate
check, hold on the destination board. The theorem takes the lifted tail
of the receiving context as a premise. It permits different source and
receiver contexts and variable indices. Recovering the tail and proving
the level bound at every reachable draw remain open.

### Why closure preserves the level bound

A permanent slot j has level j+1. An arrow into it requires source
level at most j. For an ordinary target the bound is its level.
`Region.closureInPRA` proves that checking this condition on generating
arrows suffices on an identity-coherent saturated board. Equality preserves
both bounds by the label fields, and composition uses the fact that the
target bound never exceeds its level. The induction runs over the actual
closure stages. `regionInPRA` reads the physical edge at the head of the
input context and derives the draw region when its target is permanent.
The generating arrows of all reachable boards still need verification.

### Initial boundaries and both draw instructions

`Region.initialInPRA` verifies the literal starting table at each fixed k.
`Region.planInPRA` decodes any successful machine plan and proves the
directed bound after committing it to an identity-coherent board satisfying
the bound. A roof receives arrows from the filtered region. An inserted
point has the level of its base. Each outgoing edge to an old roof inherits
the bound from the base's edge to that very roof. The automatic equal-level
case checks that its target is ordinary. These arguments include k = 0.
Transport through time travel and the archive induction remain open.

### Level bounds for reachable histories

A bridge may attain equality of levels. Its target must therefore be
ordinary. The companion check supplies a marked pair, and every mark
has an ordinary right endpoint. At a birth the target is the new point,
even if the old width equals the number of boundaries. Both injections
preserve ordinary targets during travel.

`Region.Archive.reachedInPRA` combines these facts with identity coherence
and proves the level bound on the current board and all saved pages by
quantifier-free induction on the checked prefix from the concrete launch
root. It works for every policy. `Higher.Control.reachedInPRA` now derives
the region condition from that prefix, the physical input rows and the
permanent target slot. The prefix itself, the active caller, fuel and
the lifted context tail remain premises of this local compiler step.

### Constructing the continuation tail

`Higher.Control.continueInPRA` starts with the unlifted fork rows on the
destination board. It drops both auxiliary hypotheses, leaves the values
in order and rebuilds the certificates in the environment extended by
the point actually received. The proof preserves all five row checks.
It reads the caller from the active pool, delivers its budget and keeps
the smaller pool available. Recovering the unlifted rows from the saved
page before travel is still required.

### Restoring the receiver from before the draw

`Higher.Control.replayInPRA` takes the five checks on the registered page
before the draw. It derives the page's identity data from the checked
history and its presence in the archive from the caller's registration.
The draw appends one page and one label. The proof transports all five
checks through the left injection into the return board, then opens the
witness and rebuilds the continuation. Every premise refers to input
data or the state before the two moves. The new label is arbitrary for
this preservation result. The compiler still has to maintain the input
rows, saved rows, packet availability, target slot and resource bounds
throughout a run.

### Saving the receiver at a cut

Given the checked prefix, cut placement, draw and pair commands, funds and
input row checks, `launchInPRA` installs the new caller. It verifies the
receiver on the intermediate board saved by the pair and the current rows
on the final board. `forkAtCut` recovers the receiver for a matching packet
at that cut. Later use still requires persistence through intervening moves.

### How long can the saved receiver wait?

`delayInPRA` transports the receiver across any checked interval starting
at the end of the cut. Quantifier-free induction treats a draw, paired draw,
descent and return. The archive retains the original slot. The proof pads
the label table to the later archive length and uses only its old entries.

`deferredInPRA` also allows an arbitrary suffix on the logical log. It
derives the saved rows needed for replay from the issuing cut. It still
requires the original item in the live pool and a matching packet at the
later leaf, along with the current command, row and resource checks. This
does not establish that a copied caller has the original packet.

### What identifies the receiver after a copy?

The log address suffices. Two armed calls referencing the same retained
slot read equal records. Projecting the frame and saved page from that
record gives the same environment bindings and the same projected board.
The current handles may differ. `addressInPRA` uses these facts to replay
a call against the saved rows from the issuing cut.

`Waiting.startTrack` records the address of a fresh item in its pool slot.
`Waiting.copyTrack` and `Waiting.addTrack` preserve this fact through a pool
copy and an append. `trackedInPRA` uses that invariant at the selected slot.
The compiler must still select a live item matching the current leaf and
supply the log extension, resources and current row checks.

### How does a selected packet change during a return?

`Waiting.selected` reads a pool slot and checks the source formula,
log address and packet. Installation establishes this relation. An
append preserves it. A return takes a selected item in the smaller
pool to the same slot in the copied pool with its packet computed by
`Copy.copyCode`. This follows from the actual pool map and the two armed
calls. `dispatchInPRA` projects the fields it needs from the selected
slot and proves replay together with this update for any smaller item.
It assumes the current leaf carries the selected packet.

### Which table does the recursive certificate checker read?

The original ZF checker compiles a ZF proof code to recover its table.
For positive levels the issuing program contains an additional cut.
`ByTable` reads the actual table argument at ordinary denials. It keeps
the width and live-marker checks and the original nonzero-continuation
guard. The recursive checker is parameterized by the packet test. A
quantifier-free induction transports certificates through a change of
test whenever the local rows and object edges are preserved.

`ByTable.zeroAgreementInPRA` proves equivalence of the two complete
context checks at zero boundaries. `Higher.Direct.issueInPRA` works with
an arbitrary issuing table. It transports the old rows through the draw,
pair and log append, uses the width check to construct the new denial
certificate, and establishes the selected packet for the right premise.
The earlier higher replay results still use the original context checks.
Their positive-level applications require the corresponding direct
transport and return proofs.

### What does a return restore?

`Higher.Direct.storeInPRA` also verifies the saved tail at the exact page
between the two pair births. `Higher.Direct.resumeInPRA` uses the live
selection after any checked intervening history and log extension. It
proves delivery, identifies the original program counter, left premise
and dependencies, and validates the saved tail on the actual landing
board using the issuing table. Constructing the new head from the
returned argument is a separate obligation.

### Copying the returned argument twice

The first return invokes a denial of the inner formula. The receiving
frame and the copied argument can have different object lists. The
proof reverses the delivered agreement at each position, uses the
packet's mask equation to recover scope, and attaches the resulting
negative certificate to the restored tail. This is `Direct.firstInPRA`.

For the next return, `Direct.edgeInPRA` carries the previous agreement
through the right side of the merge and composes it with the reversed
receiver agreement on the closed board. It also transports the order
edge from the two source slots. The resulting pair has a common owner,
passes both the table and physical checks, and exposes the copied packet
at the right child of the new head. Both rules assume a delivered call
and a checked tail. The second rule also requires the source edge,
slot bounds and the agreement with the outer call's images at invocation.
Connecting these premises to the compiled control path remains open.

### Two consecutive return commands

`Direct.liveInPRA` starts with a specified slot in a live pool.
After the merge, the packet read from the returned pair selects that
same slot in the image pool. The call is armed and affordable there.

`Direct.commandsInPRA` starts immediately after issuing the inner cut.
It uses two specified command equations and two armed receivers,
one at each invocation. The order atom has rank zero, so the first
return sets the grade to exactly the rank needed for the second.
The first return provides the agreement and the copied source edge
needed by the second. The proof records the surviving inner call in
a singleton pool and selects its image by reading the new pair.
The theorem still assumes the receivers, the command equations, the
initial grade and edge, the binding and width checks, and the final
restored tail. These must be obtained from the compiled execution.

### Avoiding a grade drop and recovering the older receiver

An ordinary return through the order atom sets the grade to zero.
The later denial needs positive grade. When the order assumption is
already available, `Direct.contractInPRA` selects its proof and
duplicates it at the head of both checked arrays. The left premise
has the required table placement, funds, width and physical order
edge on the unchanged game state. The compiler can therefore advance
its private program counter without issuing the atomic cut.

`Direct.pathInPRA` verifies an inner cut and two returns. It starts
with the older receiver recorded on the intermediate receiver's
page. The draw and pair preserve the grade and order edge. The first
trip restores the older receiver from the page and the second trip
selects the returned argument. The statement assumes the four command
equations, incoming cut data, saved receiver and clock relation,
slot bounds and restored tail. It does not yet construct the driver
or connect the contraction to the full path.

### An eight-command reduction

`Direct.eightInPRA` connects these rules. Starting with the outer
cut on an order atom paired with a denial, it checks three draws,
three pair births and two returns. The redundant atomic cut takes
no physical step. The proof obtains the intermediate receiver from
the second birth pair and records the outer one on its saved page.
The last return restores the original tail. To avoid assuming the
tail in order to verify the prefix that preserves it, the proof first
runs the return lemma with empty arrays. The resulting prefix carries
the saved page through the interval. The same lemma then attaches
the pair to the actual restored arrays. Both applications use the
same commands and physical histories.

The conclusion includes the checked prefix eight steps later, the
exact final grade, and the selected live argument. The hypotheses
include the local table shape, bounds, physical and logical input
arrays, and eight command equations. Generating these commands at
the appropriate compiled sites and continuing the service remain
separate obligations.

### The compiled site

`Direct.entryEq` proves the cell equation for the lowered
`withHigher` deduction. Its five remaining subtrees are the actual
instance, split, witness and two clash sites (the witness is the left
child of the inner cut). The order assumption comes from membership
in the source context. Reachability from the compiled starting site
gives the two index bounds through the witness path.

`Direct.siteInPRA` uses these facts for the actual source table and
the encoded entry cell. It still takes the placement and funds at
that entry, the logical and physical arrays, the environment and
grade bounds, and the eight command equations as hypotheses.

### Generating the eight commands

The return addresses can be calculated before the first draw. If
the initial board width is W, the first key and mark are W+1 and
W+2. The next cut starts at W+3. Both returns use the same grade.
`Direct.returnOffsets` proves that these calculations agree with the
two full packet decodings, including the origin of each call.

`Queue.blockCode` is a primitive recursive program taking the width,
grade and continuation. `Queue.driverCode` consumes its commands in
order. `Direct.executeInPRA` replaces the eight command hypotheses
with a single equation specifying the initial queue. It verifies
the final prefix, exact grade, restored certificate and continuation.
The surrounding compiler must supply the initial queue at the
appropriate site and continue from the resulting state.

### Ten commands through the higher call

`Direct.tenInPRA` adds the draw at the designated permanent slot and
the return to the saved existential branch. The initial width determines
the two saved counts and the original key and mark. Applying the two
copy shifts to those addresses gives the return command, preserving the
original key as its origin. The proof checks the ten moves, recovers the
queue continuation and supplies the placement and funds of the resumed
branch. It requires the upper object to be a permanent slot. Establishing
that condition in the compiler and validating the returned witness remain open.

### The witness on the restored page

`Direct.serviceInPRA` now validates the witness. The left child of the
returned conjunction supplies the edge at the drawing site. The saved
coordinates in the existential call are exact, and each live endpoint
agrees with the corresponding argument. Transferring both edges gives
a roof strictly between the required points on the resumed board.
The proof restores the saved tail, puts the existential certificate at
its head, and supplies the placement and funds of the witness instruction.
It checks the head physically and the entire context against the actual
source table. Physical alignment of the entire tail, continuation through
the witness instruction and the global compiler remain open.

### Physical alignment of all restored rows

`Direct.alignedInPRA` retains the physical checks for every original row
through the three cuts, the saved page and its return. The induction on
proof trees uses the checker for the actual source table. Both denial
leaves and the existential proof are then added to the restored rows.
This gives the complete logical and physical context for the witness
instruction under the same entry hypotheses as `serviceInPRA`.

### Descent to the original subderivation

`Direct.childInPRA` continues through the witness instruction, two
conjunction decompositions and two context restrictions. The new
environment is live and has room for the additional variable. The
original context is lifted with its logical and physical certificates.
The result includes the three new hypotheses, the exact grade after the
return, and placement and funds for the lowered subderivation. The
queue must still be supplied at the entry site. The grade after return
is the rank of the existential formula, so further calls need a separate
grade argument.

### Keeping grade one for another higher call

`Direct.stableInPRA` parses the existential formula and upper index
from the actual book address. The primitive recursive queue loader reads
the upper object from the current environment. The last return requests
grade one. The two earlier calls each start at full credit, so both
caps leave enough credit on the copied ticket. The checker still sees
the original existential formula. This proves the same child conclusion
with grade one available for the next higher call. Compiler dispatch,
the permanent-slot invariant and credit for other calls remain separate
obligations.

### The actual power-set branch

Book index k goes with k+1 permanent boundaries. The earlier path
lemmas used a single index for two independent parameters. The proof
now separates them and `Direct.stableInPRA` specializes to the actual
positive boundary count. `Fixed.reachesService` follows the twelve
edges from the lowered full-power deduction to its higher call.
`Fixed.powerInContext` derives the permanent-slot premise there from
a named boundary in the incoming frame and the two object extensions.
Agreement with a permanent point forces literal equality, including
after a copy. The compiler still needs to establish the frame hypotheses
and issue the queue on every traversal of this path.

### All levels of the compiled book

For each j ≤ k, `Fixed.serviceAt` follows a concrete path from the
actual manuscript to the higher call at depth j+3. Distinct levels
have distinct paths. The frame context is computed by following
the path, including the substitution under each shared witness.
`Fixed.canonicalInPRA` verifies the ten-command transition on the
frame obtained by opening k through k-j in order and then binding
two in-range arguments. The proof derives the width check, live
objects, depth bound and permanent slot. It still assumes that the
compiler reaches this frame with checked rows, placement, funds,
credit and the specified queue event.

### Computing the program counter

`Fixed.placed` proves placement for every reachable book site in the
source table for k+1 boundaries. Unary nodes preserve the counter.
A cut consumes its own row and the right branch also skips the left
subtable. Starting at the right child of the refutation cut gives
`Fixed.locatedInPRA`, which derives placement at the power call
without a supplied counter or placement hypothesis. This is a table
identity. Execution must still produce the required state there.

### Paying for a path

Each edge of the compiled book reduces the depth by at least one.
`Fixed.pathBudgetInPRA` derives the demand bound and four units of
board fuel per edge, including the initial refutation cut.
`Fixed.fundedInPRA` therefore needs only the pointer and cumulative
fuel comparison for the path in place of a site-specific funding
assumption. The comparison propagates across a draw, a restored
page with unchanged controls, and both outcomes of a marked cut.
`Fixed.firstCreditInPRA` checks the first four physical steps of the
existing prelude and establishes the comparison on both the saved
and live boards. Later returns and queue dispatch still require a
dynamic invariant. Board fuel and return grade remain separate.

### The exact cost after the three returns

The ten-command power-set service spends exactly six units of board
fuel. The first two cuts use their live boards. The third contributes
the saved board, whose controls are recovered from the final receipt.
This accounts for the intervening draw without charging it against
the restored page. `Fixed.fundedInPRA` now propagates the cumulative
fuel comparison to the child ten edges below the service site.
`Fixed.exitInPRA` supplies placement and funding there from that
exact cost and the entry comparison. This still requires the compiler
to issue the service at the correct frame.

### Reading the board when a request is dispatched

The queue recurrence receives a clock, an event and the original input.
To supply the missing registers, `Feedback.simulate` computes the
registers and event together by primitive recursion. Quantifier-free
induction in `Feedback.synchronizedInPRA` identifies both components
with the actual execution for every input and clock. No legality
assumption is needed for this identity.

A controller can therefore read the board produced by its current
command when it selects the next event. `Fixed.dispatchInPRA` takes a
request containing the site, objects and continuation, computes the
width after that command and runs the ten-command service. It assumes
the request is present and the frame and legality conditions hold
at entry. The compiler still has to produce those conditions.

### Finding the returned witness without a saved prediction

After a draw and return, the new point is the last point of the
pasted board. `lastImageInPRA` proves this from the width equation
and the copy map, including the case of an empty ordinary part.
`readPoint` identifies that point with the service witness.
The continuation saves the old environment and its remaining data.
Both the next command and the next queue update use the same
extended environment, even if that command changes the board.
`Fixed.nextInPRA` verifies these equations along with the ten
legal moves and child checks. The next command's legality and the
production of the entry request remain obligations.

### Entering the bounded definition

The lowered child of the power service starts with the cut from
`withInsert`. The continuation issues a progress draw and queues a
marked pair. Its remaining program receives the recovered environment
and both register states of the draw. `Fixed.screenInPRA` extends
the legal prefix by twelve commands in all, preserves grade one,
and checks placement and funding of the cut, including the saved
and live boards. It remains conditional on the service entry
invariant. The proof does not yet execute the insertion leaf.

### Reaching the insertion leaf

The negative branch of the definition cut contains another cut on
the two failure tests. `Fixed.leafPath` identifies the actual leaf
with object arguments 0 and 3 and the specific subset test.
`Fixed.insertInPRA` runs both cuts after the service, giving fourteen
commands from the entry assumptions. It checks the saved and live
budgets, the grade and the table location at the leaf. The subsequent
insertion and return still require their own argument.

### Why must insertion and both roofs share a draw?

The first roof must mark the inserted point, and the second roof must
mark the first roof. Starting a new draw resets the continuation flag.
The three births therefore use flags 0, 1, 1. Insertion.marksInPRA checks
both marks and optionsInPRA verifies both immediate returns when the
budget is positive. Fixed.leafInPRA derives permission from the actual
service request and proves that the draw extends the legal history,
spends one unit and preserves the caller's link. The last draw here is
a physical history extension. Its scheduling remains open.

### Can the insertion leaf return to the saved caller?

Fixed.returnInPRA proves the physical return from the same service
premises. After insertion, the remaining fuel pays for two roof pairs.
Each pair preserves the previous links. The original caller has full
credit from the launch budget, so the return can keep grade one.
Dropping the last four moves gives precisely the tape at the leaf.
The proof checks legality of the resulting tape and the reserve state.
Scheduling these moves in the recursive driver and proving the logical
payloads survive the return remain open.

### How does a policy issue the three births as one move?

Batch.Mixed accepts ordinary tickets, numerical rows and insertion draws.
Its primitive recursive interpreter maintains the reserve and identity
conditions. Mixed.sameProof uses quantifier-free induction to copy a
checked ordinary prefix up to a primitive recursive switching time.
Fixed.scheduleInPRA uses this construction at the leaf. It recomputes
the returned point from the input and the service clock, issues one
insertion, and checks the resulting scheduled prefix. This theorem
assumes the reached leaf facts. The scheduling proof currently ends
at the insertion. Mixed.reductionInPRA still requires the uniform
command sentence.

### Can the scheduled play return and hand control to another policy?

Fixed.segmentInPRA starts with the service request and its local
preconditions. The service clock is a primitive recursive function of
the input. The policy follows the ordinary stream for fourteen moves,
issues the insertion draw and two roof pairs, then travels using the
caller recorded before insertion. The proof checks the resulting
eighteen-move extension through the return. At the next tick the
given continuation receives the actual registers. Its own guard
remains to be proved. This local theorem uses a single switch from
the ordinary stream. Recursive use requires a proof that later
entries recover the required logical data and credits.

### Can either of the two new pairs be called after the return?

Fixed.rightsInPRA retains both copied links, including the saved page,
pivot, translated histories and exact credit. Both have credit N − 1,
at least twelve under the source budget. The grade-one travel guard
holds separately for each choice. Mixed.repeatInPRA also checks the
four moves after any passing mixed prefix given the local entry facts
and command equations. It does not require a prior ordinary run.
These are physical links. Identifying their logical contents and
deriving the entry facts at every recursive call remain open.

### What do the surviving pairs represent?

TableCopy.copyInPRA registers the two insertion failure formulas at
their respective births. It checks both source records with the
insertion label at the original clock. The second registration extends
the log used by the first. The return preserves the saved frames and
references and translates the live keys, markers, parameter images
and histories. The proof takes the actual table as a parameter.
It requires the local instructions and entry facts, a live environment,
a synchronized label list and bounds for both formulas and the label.
Closing these premises for the service and establishing the full
recursive invariant remain open.

### Where do the two extra credit bounds come from?

The insertion formula contains the negations of both failures.
The grade bound for the cut therefore covers one unit beyond each
failure's required credit. Fixed.filterPricesInPRA also derives the
charge for the actual filter code from its scope and the matrix
renaming lemma. Fixed.protectedInPRA recovers the live environment
through both cuts and applies these bounds at the service leaf.
For every incoming label list synchronized at that leaf, the proof
registers both denials and restores synchronization after seven births
and a return. It leaves the incoming label contents and the validity
of the prior logical log to the recursive invariant.

### Do older source checks still pass after recording both failures?

Fixed.checkedInPRA preserves the origin and scope checks of the
incoming log and proves both checks for the appended entries.
Every old label remains at its former index. Each new frame uses
the actual insertion point, with the receiver length giving the
scope bound for the filter. The theorem assumes a synchronized
label list and an incoming log passing these two checks. It leaves
the saved-page and recursive dependency checks open.

### Can each failure still retrieve the page it needs after the return?

TableCopy.Pages.pagesInPRA proves the saved-page check for the extended
log given the incoming check and the four mixed command premises.
Both new entries use the page saved after the first roof. The proof
checks its two dots, width and fuel, and carries the earlier entries
through the draws and the return.

### What can a reader recover from the two copied failures?

Fixed.pagedInPRA uses the fuel available at the actual filter cut.
Given synchronized labels and passing origin, scope and page checks
at that cut, the returned log passes all three checks. For each copied
packet the reader retrieves its saved dots and fuel, the matching
source label and formula, the scope check and the empty dependency
fields. This statement concerns the two new packets. Handling arbitrary
older proof captures still requires a recursive invariant.

### Can an older call still reach its children?

ArchiveRows.returnInPRA proves that a request at an older log entry
still finds a strictly earlier child after both failures are appended.
It retrieves the ledger reference, the directory slots for the three
dependency lists, and the numerical and shadow checks. The incoming
archive must pass these checks. Their preservation uses no assumption
on the source table. Physical validity of the certificates indexed
by those slots is a separate obligation.

### Does the selected certificate still hold on its saved board?

PhysicalBook.physicalInPRA verifies the physical book across the
insertion, two pairs and return. Each row uses the supplied source
table for a nonzero continuation. Its saved board is addressed through
the parent entry. On a child request the directory selects one row
for the payload, annotation and reference together. This proves
preservation from an incoming checked book. Construction of that book
through arbitrary calls remains open.

### How can a new parent acquire a directory?

PhysicalBook.Packing fixes the proposed parent entry while assembling
its context. Each negative entry adds a physical certificate on the
parent's saved page. Positive entries require no such slot. Both cases
extend the frozen numerical and shadow checks. At the end the context
must agree with the one in the proposed parent. The theorem oneInPRA
starts with a checked book and one child, registers the parent and reads
the child back. It assumes the saved page, the child's physical data
and clock, its certificate shape and matching shadow certificate.

### Where does the saved page come from?

Packing.cutInPRA derives it from the marker of the actual pair drawn
after the cut tick. The child's live physical data survive the tick
and the first draw. The marker then saves precisely that board. The
theorem produces the passing prefix, the armed parent and the checked
child lookup at the parent's actual log entry. Packing.mixedInPRA
gives the pair part for a mixed prefix. The one-child statements
still require a live incoming child and matching numerical evidence.

### Can the selected child run after travel?

Resume.travelInPRA restores the selected child on the merged board.
It requires an ordinary parent, a request in the saved context, the
return command and sufficient grade. The restored child can itself
be special. Resume.roundInPRA composes registration and return for
one negative input. It proves the next passing prefix and preserves
the checked book. The return command and grade remain hypotheses.

### How is the immediate return chosen?

Resume.runInPRA takes one primitive recursive queue entry computed
from the initial width, the parent formula and the remaining queue.
It derives all three commands and leaves the specified tail. The grade
required at return follows from the incoming grade by preservation
through the cut. This is a local queue segment with a given initial
entry. Scheduling the whole proof still requires a compiler.

### Must the compiler guess a numerical certificate for a denial?

Resume.leafInPRA constructs both certificate trees directly from the
incoming physical denial and agreement of the two numerical readings
of its formula. It uses the dynamic negative-formula equation and
works with a number variable for the formula code. The intermediate
packing theorems also use dynamic insertion, so the compiler need
not supply a quotation proof. Positive composite proofs still need
their own recursive certificates.

### What if a conjunction hides a denial?

The shallow directory alone cannot recover a denial exposed by
splitting a conjunction. Nested.tree checks each denial's packet
and its physical link in the same recursive tree. The link carries
a saved page, level, consecutive clocks, credit and histories.
Each reference must precede the enclosing bound. The two projection
theorems recover either conjunct's denial. Nested.underBindersInPRA
also handles an intervening object binder and number binder. These
are local constructors and elimination rules. Preservation during
copying and integration into the compiler remain separate steps.

### Does a saved composite still work when the caller returns?

Nested.acrossInPRA carries the same recursive certificate through
the seven new pages and two appended failures. Travel restores
the saved side of the merge, including the links at every nested
denial. The proof uses course induction on the certificate code.
It does not yet cover the live argument on the moved side.

### What changes when a live denial crosses the boundary?

Right.copyDenialInPRA reconstructs its packet from the physical link
read out of the old tree. It shifts the two dots, histories and argument
bindings, caps the remaining credit and preserves the saved reference,
clock and pointer. Right.joint checks agreement on the destination board.
Right.moveExt proves that moving a frame commutes with binding an object
at its shifted handle or a number at its original value. The denial case
requires enough credit for its referenced source formula. Extending this
to all descendants still requires a recursive program and a credit bound.

### Does the root formula pay for all nested denials?

Yes. Right.copyTreeInPRA takes one bound on the rank of the root.
A conjunction bounds the ranks of both children. Either binder preserves
the body rank. At a denial, compatibility equates the receiver body rank
with the saved source rank. The outer negation supplies the successor
needed for the source charge. No list of individual leaf bounds is needed.

Right.run is a primitive recursive program on certificate codes. It
selects the live children, reads their transformed payloads and rebuilds
the parent. The proof uses quantifier-free induction on a bounded table
of results for smaller codes. It establishes the nested certificate
predicate for the output on the merged board. The compiler still has
to furnish the initial certificate and root bound at each call.

### Can the two sides still be used together after a return?

Right.togetherInPRA checks both trees on the same final board and log
after insertion, two pair draws and return. It retains the original
certificate for the saved side. The live argument survives each debit
and birth before Right.run copies it. The budget must cover the successor
of the live formula rank, since the return consumes one unit. This is a
closed PRA deduction conditional on the segment inputs, commands, both
initial certificates and that single budget inequality.

### Which packet does the original checker see?

Erase.run projects the packet from each enhanced pointer and recurses
on both children. Erase.eraseInPRA proves the resulting certificate
passes the table checker with the same owner, formula and payload.
The two child projections commute with erasure, including below binders.
This prevents an unrelated packet from being substituted at a descendant.
Erase.base recovers the original ZF checker when the table is the ZF table.

### Does the proof of a clash need a separate link for the selected denial?

Shelf.clashInPRA obtains the link by selecting the denial in an aligned
context. For an ordinary call it also selects the argument and uses the
return receipt to pay for copying that argument. Compatibility identifies
the two ranks, so the current grade need only cover the argument rank.
The deduction assumes the checked prefix, current state, issued request,
both membership tests and the ordinary branch condition. It proves the
next prefix passes and validates the copied argument on its actual board.
The copied formula and bindings still belong to the receiver. A further
proof must restore the source formula and saved frame.

### How does a copied argument acquire the saved source formula?

Shelf.restoreInPRA derives the ordinary return from the same premises.
The actual return rows relate the saved bindings to the translated
history images. Restore.restoreRows composes that relation with the
argument comparison on the post-return board. The resulting comparison
only requires agreement at occurrences. The two frames can differ.

The path induction in Retain.PhysicalReturn rebuilds the certificate at
the source formula in the saved branch frame. It preserves the payload of
Right.run and the active pointer. At nested denials Restore.row composes
the inner comparison while retaining its own source, reference and link.
Using the legacy uniform shift here would move permanent witnesses.
Attaching the restored argument to the historical tail and verifying the
compiler invariant across all instruction cases remain separate steps.

### How is the tail of the resumed context found?

Shelf.Store.stepInPRA reads the selected denial's reference from the
current context. Its log slot fixes the saved frame, formulas and payloads.
The parallel list of certificates has the same length as the log. The
checker verifies each list at its own historical board and bounds every
nested reference strictly below the entry index. The clock equation
identifies that board with the page used by this return.

The saved tail moves to the new board. Shelf.raiseTree first allows the
maximum of the two reference bounds, then uses the index inequality to
reduce the maximum to the active bound. This leaves the new argument free
to refer to later entries. The resulting context contains the restored
argument followed by the entire tail. The same store passes at the next
step. The command, grade, context membership and ordinary branch premises
still have to follow from the running compiler.

### What does the controller actually emit at a checked clash?

Shelf.Control.checkedInPRA reads both membership tests from the enabled
clash instruction and recovers the current machine from its checked
prefix. A primitive recursive handler reads the selected packet from
the pending state and emits the return command. Its post-move handler
writes the resumed instruction, frame, context and log data. Other
tags go to the supplied fallback. The theorem assumes this pending
state, the ordinary branch, the store and active context, and enough
register grade for the selected rank.

### Must successive clash ranks decrease?

The ordinary return can dispense with that premise. Shelf.Carrier.fixedInPRA
uses an auxiliary grade of zero or one. It proves the copying bound from
the actual key credit, separately from the grade written to the reserve
register. At grade zero the auxiliary funding condition reduces to zero
equals zero. This works for an ordinary return even if the selected
formula has arbitrarily high rank. Grade one requires the old register
to cover one and the paying key to cover two. A key of credit one at an
atomic body illustrates why the current rank bound alone cannot ensure
both conditions. Further services that require grade one need an invariant
preserving the additional credit.

### How does a denial retain the extra unit?

The recursive checker now requires each registered denial of F to
carry at least rank(F) + 2. The copy of an argument G needs a cap of
rank(G) + 1. At a denial node the latter equals the strengthened
requirement, since negation raises rank by one. Both the old credit
and the cap meet this bound, so their minimum does too. At a pair
or binder the bound passes to the children. The fixed-grade handler
now derives its key payment directly from the selected tree. For
grade one it still needs the register to cover one.

Fresh.start bounds demand by the original fuel, leaving room in
the physical budget. Fresh.cut, split and unary pass this bound to
the children. Fresh.tower handles the extra initial cut. Fresh.right
installs a newly registered denial and lifts the existing tail to
the longer log, assuming that tail has reached the destination board.
The stronger copy theorem and mixed return now require the extra
unit in their inputs. The game and the copying program are unchanged.

### Which board does the cut save?

Fresh.issueInPRA proves both sides of an ordinary cut from one checked
prefix and the two commands. After the preliminary draw, the first
member of the pair determines the board to save. The second member
adds that board to the archive. Fresh.paired transports the same input
context along both paths, keeping one copy on the intermediate board.
Fresh.save identifies its archive address from the pivot time and
registers the context at the old log length. The right branch receives
the fresh denial followed by the transported context. Both subtrees
inherit their budget bounds. The theorem takes the command equations,
cut position, width, environment and initial invariants as premises.
It does not yet derive those premises for every compiler state.

### Can the same controller choose both cut commands?

Fresh.Dispatch.cutInPRA removes the two command equations from the
premises. The controller receives a cut request, emits the preliminary
draw and then the pair, and retains both resulting register states
with the request payload. The previously checked clash handler runs
on the same controller with these branches as its fallback. The cut
request still has to come from instruction decoding. In this local
theorem its payload is arbitrary and the output contains the two
register snapshots. A further decoding step must construct the right
branch state from them.

### How is the right branch recovered from the queue?

Fresh.Dispatch.Decode.enabledInPRA starts with an enabled cut at a
checked source instruction and the corresponding pending request.
The decoder reads the intermediate register word and the cut fields
from the resulting queue. It constructs the two handles, reference,
saved histories, proof tree and extended log. Its output is the same
branch format used by a return. The program takes only the original
game input and queue. It does not rerun the controller.

The right child satisfies the same local running conditions, including
source checking, placement at the address after the left subtree,
width, environment, funding and the saved and active contexts. The
left child has the expected placement, source judgement, width and
demand bound. The request still has to be scheduled by the compiler.
These local conditions alone do not supply the saved source judgement
when a later clash returns to the left child.

### Where does the left child's source judgement come from on return?

SourceLog.holds checks each actual log row. For a nonzero continuation
the row must supply the left child's proof in the extended context,
its width check, its demand bound, and live object bindings below the
original pivot. SourceLog.cutInPRA writes these facts at the cut and
preserves grade one. A zero continuation has no left-child obligation.

SourceLog.clashInPRA reads the row at the reference selected by the
denial. The pivot survives on the restored side, so the saved bindings
are still live. The branch frame has the same bindings. The theorem
recovers the running conditions at the saved child, including its
source judgement, and preserves the source log and grade one. The two
theorems share the controller. Both assume that the enabled instruction
has already been scheduled. The clash theorem requires a nonzero
continuation and leaves service dispatch separate.

### Who schedules a cut or an ordinary clash?

Schedule.state now pairs the local conditions with a queue computed
from the branch. A primitive recursive selector tests the full source
cell and reads the continuation of the selected denial. A nonzero
continuation at a clash schedules a return. A zero continuation passes
the whole branch to the service handler. A cut produces a two-command
request. The intermediate queue passes through unchanged. After the
pair, the controller reconstructs the right branch before selecting
its next command. After a return it selects directly from the resumed
branch.

Schedule.cutStepInPRA and Schedule.clashStepInPRA take this same state
to another instance of it after two moves and one move respectively.
Neither assumes a pending request equation specific to its instruction.
The scanner must enable the relevant rule. The extra annotation and
children fields in a cut reference are zero, since the recursive store
already retains the proof trees. Other instructions and zero-continuation
services still require their own handlers.

### How does replay begin, and how does it handle weakening?

Seed.zfInPRA constructs the scheduled state at time zero from the
actual ZF contradiction checker. The initial program reads the proof
from the game input. The empty frame has live bindings, both stores
are empty, and the reserve grade is positive. For positive boundary
counts the source has an additional hypothesis. Seed.beginProof
separates its realization from the other initialization conditions.

Thin.keepInPRA, singleInPRA and freshInPRA handle the three weakening
rules. The selector computes the restricted payloads and proof trees
from the child context. One draw pays for the instruction, preserves
the grade, and extends the physical archive. The log is unchanged.
The resulting state is already scheduled. The same handlers for cuts
and clashes apply with Thin.send and Thin.advance as the fallbacks.

### What happens when the instruction opens a pair?

Thin.unpackInPRA selects the checked conjunction and adds both child
trees and payloads in the order required by the child context. The
payload and proof lists are read independently at the same formula.
The stored owner of each child agrees with the current environment
through the parent. Thin.unaryStep supplies the common draw and
archive update for this instruction and weakening. Thin.insertedInPRA
also handles removal of the inserted second assumption.

### Joining two selected proofs at a terminal split

Two stored proofs can agree with the current environment on both lists
of bindings while carrying different frame codes. The numerical path
induction now admits a second case for identical formulas with equal
binding lists. Entering either binder preserves that equality. At a
denial the caller is transported along the two list equalities and the
registration data are retained. This gives Join.align without an extra
board hypothesis. The original physical return case still checks board
closure and occurrence agreement.

Join.splitStepInPRA builds a pair from the two selected proofs at the
current frame, then executes the same return as an ordinary clash.
The denial is read in the extended context. A zero continuation leaves
the original branch available for service, as checked by Join.service.
The service transition itself remains separate.

### Binding a witness and recovering its instance

The two binder operations use the same numerical path induction with
opposite directions of slot transport. Binding.liftValid lifts an old
formula when a witness enters the frame. Binding.restoreValid recovers
a body from its substitution at an in-range slot. At a denial both
operations transfer the caller comparison and keep the entire saved
registration, including the original credit and strict reference bound.

Raise.witnessInPRA opens the selected proof, proves the witness is on
the board and checks the lifted tail by position. Equal formulas at
different positions can still carry different proof records.
Instance.instanceInPRA uses the source width check to justify the slot
and a diagonal board hypothesis to justify self-agreement. It constructs
the existential proof and retains the matching denial. These two
statements concern proof contexts. Scheduling the corresponding game
instructions and supplying the diagonal invariant remain separate.

### Executing the two binder instructions

Raise.stepInPRA now carries the witness operation through a checked
roof draw. The next source judgment uses the extended frame and its
new width. Instance.stepInPRA selects the body at the requested slot,
reconstructs the existential and executes the ordinary return when
the continuation is nonzero and the current board is diagonal.
Instance.service leaves the original branch available at zero.
The diagonal premise and the zero continuation still require separate
proofs in the global replay argument.

### Why does every reachable object agree with itself?

Reflexivity.checkedInPRA proves this for every policy and every checked
prefix. The fourth initial roof and each subsequent draw end with a birth,
which closes the graph. A return uses the diagonal of the merged graph.
Descent changes only the controls and preserves width and edges. These
cases give quantifier-free induction on prefix length. The incoming
board needs no diagonal assumption. Instance.stepInPRA now obtains
self-agreement from the prefix already stored in the running state.

### Entering the thirteen library proofs

The original source scanner can recognize a call to a stored proof.
The next instruction needs the stored proof itself. Books.enterRoot
uses the exact child address and context from the calling cell and
promotes that root to TowerReplay.rules. The ordinary weakening step
then executes the draw and restricts the context. This covers the
diagonal, symmetry, two congruences, two saved proofs and seven axiom
entries. Books.beginInPRA initializes ZF with the enlarged scanner.

These entry results do not yet evaluate each instruction inside the
library. In particular the current nested tree test checks registrations
at denials but does not constrain positive atomic payloads. Atomic
checks and service-specific log validation must accompany global replay.

### What happens at a zero continuation?

The controller now saves both the precise call and its initiating branch.
It issues a grade-one return and places the resulting registers beside
that request. Service.cross derives permission without a placement
certificate for a zero subtree. It uses the physical registration to
recover the original key history and the saved page, transfers the
binding comparisons, and rebuilds the copied argument at the receiver.

Transfer.clashInPRA, splitInPRA and instantiateInPRA verify this move
directly from the corresponding instruction, the running state and a
zero continuation. Their conclusion includes the longer checked prefix,
an unchanged source log with the selected pointer, the returned proof,
the relocated store and the next queue word. The destination handler
still needs a check on the selected record before it can continue.

### Which service did the return select?

A zero continuation can name a minimum, a regular service or a set service.
The new check reads the exact record selected by the receipt. For set
services it also recovers the page and source evidence from the filtered
log. Ordinary continuations need no service tag.

The PRA proofs initialize these checks at the empty ZF root, preserve
them through both commands of a cut, and classify a delivered record
after the physical return. The classification assumes the checks held
before that return. Constructing the checks at every service birth and
executing the resulting branches remain open.

For a delivered set record, the frame forces one of three cases.
The two insertion cases recover the corresponding hole, live arguments
and page demand at zero. The collection case recovers the two-argument
scope check, collection hole, charge bound and page demand at one.
`Safe.deliverInPRA` proves this disjunction alongside the minimum
and regular alternatives, retaining the selected record throughout.

### How are both insertion records admitted?

For the mixed stream, `Safe.insertionInPRA` checks the insertion,
two pair commands and return. Given the command and input checks,
scope, prices and synchronized labels, both new records pass the
funded gate. The proof obtains each grade bound from the corresponding
origin check and reads the credit of the actual new roof. It preserves
the filtered checks for earlier records and recovers the copied pair
and synchronized labels at the fourth step. The mixed stream has its
own register recursion. The scheduled controller still needs a proof
linking its commands to this construction.

### Can the controller schedule insertion more than once?

A three-birth draw cannot be split into three ordinary draws because
the continuation flags would change. The controller therefore stores
a mixed register and a queue together. At each step its continuation
reads the old and new registers. Quantifier-free induction in
`Controller.syncInPRA` identifies the simulated register with the
physical one at every time, without a legality assumption.

`Controller.ordinaryInPRA` verifies one ordinary ticket on these
registers given its local guard and the preceding mixed prefix.
`Controller.Block.playInPRA` takes the insertion queue, physical
preconditions, scope, prices and synchronized log checks. It derives
all four commands and checks the return and both new records. The
queue at exit retains all four resulting registers and the original
payload. No first-switch condition occurs. A complete driver still
has to produce the entry queue and handle the exit.

### How can a later insertion find the right page?

A separate primitive recursive tape follows the mixed registers.
Ordinary moves compare the two physical log lengths and add zero,
one or two empty labels. An insertion writes its formula and object
arguments on the first new page and pads the two roofs. Each subsequent
pair adds two more empty labels. The return leaves the tape unchanged.

`Controller.Labels.Records.blockInPRA` proves that these seven new
positions agree with the source checks and that both new service
records point into the archive. It adds two empty proof contexts to
the saved contexts and retains all earlier entries. The corresponding
`plainInPRA` preserves these checks for every locally permitted ordinary
ticket. These laws cover the stored contexts. The active proof trees,
the production of the entry queue and the exit handler remain separate
obligations.

### What proof trees can the caller use after insertion?

The two copied records now give active denial trees. The proof checks
the transported object coordinates against themselves, using the
preserved mask to read the width test. The right branch changes the
outer membership test to the order test using the scoped retagging
lemma. Both width tests follow from the original one-argument scope.

The return reduces the available credit by one. The controller needs
one more unit in reserve for the next use of a denial. In
`Controller.Labels.Active.runInPRA` the premise that the budget
exceeds the parent insertion key's requirement by at least one
supplies both bounds. The theorem includes the four commands, the
checked archive, and both trees at the final log. The entry still
requires a queued request and its physical and source premises.
Integration with the surrounding derivation remains open.

### Where do the two order facts come from?

The lower endpoint must be the selected argument. The upper endpoint
must be a roof above it. Insertion alone would give only the first
edge. With these premises the new point lies between the two endpoints.
Both edges survive the two roof births, both pairs and the return.
All three points are then read through the same copy map.

For a frame with empty numerical bindings, both transported denial
trees can be rebuilt at the same extended frame. The returned point
agrees with itself by the saved coordinate check on the first record.
`Controller.Labels.Active.Edges.executeInPRA` combines the two order
atoms and the two denials, binds the new point and produces a proof
of the parent insertion key. It verifies both the nested proof and the
physical checker on the very same tree. The entry and endpoint
premises still have to follow from the source branch. Resuming the
caller with the computed proof remains open.

### Reading the insertion premises from the source rule

Which endpoints does the command use? `Source.runInPRA` reads the two
indices and the matrix from the enabled instruction 18. The three
membership tests select the roof, order edge and denied target in the
same context. Physical and ledger checks on those occurrences give the
edge and the roof flag. For a permanent endpoint the flag comes from
its stored dot. Diagonal scope gives the two index bounds. Rank equality
transfers the selected denial's spare credit to the requested target.

The result includes the four checked moves and the output proof tree.
The request still assumes diagonal scope for the edge, the level and
credit bounds, both aligned checks, the fresh pair and the controller
entry conditions. Preservation of these premises and resumption of
the caller remain open.

### Computing the returned proof from the exit queue

How does the caller obtain the certificate after the return?
`ReturnCode.program` takes the initial input and the tag 14 queue.
The queue carries the entry register, the source data and the registers
saved by the four moves. The program reads the first two intermediate
registers and reconstructs the two denial certificates. It returns the
parent frame, insertion formula, proof value and proof tree.

`ReturnCode.deliverInPRA` proves that the actual queue at step i + 4
produces the required frame and formula. Its computed value and tree
pass the nested checker, and that same tree passes the physical and
ledger checks on the returned board. This uses the entry hypotheses
above with the indicated data in the queue. The next task is to use
the answer at the saved continuation.

### Which page must receive the answer?

The preceding decoder uses a fresh pair. After a copy the denied
formula can refer to a different pair with less credit. Returning to
a fresh pair alone does not identify the required continuation.

`Selected.playInPRA` reads the pair, origin, page and credit from
the very occurrence selected by the denied insertion key. It checks
the four physical commands with this pair and identifies the actual
exit queue and board. The proof uses grade at least one. The saved
credit pays for the return, and its predecessor covers both new
denials with a unit to spare. No assumption that the selected pair
is fresh or has the full initial credit is needed here.

This proves physical execution for the selected return. Transporting
the two new proof trees and decoding them for this more general page,
then resuming the selected continuation, remain open.

### Can the returned trees survive the smaller credit?

`Selected.deliverInPRA` now verifies the computed answer for the selected
page. The two new records each start with the global budget. Each
copy gets the lesser of that budget and the actual return cap. The
selected denial supplies the bound for the cap. The entry condition
also bounds its credit by the global budget. These two bounds leave
a spare unit at each new denial.

The decoder reads the saved page and paste fields from the queue,
reconstructs both certificates and combines them with the transported
edges. Its single tree passes the nested, physical and ledger tests.
The entry still requires the credit bound, an empty numerical
environment and the source and queue invariants of the selected
block. The new records must also be available to later calls.

### Does the selected record still identify its caller?

`Selected.resumeInPRA` preserves the selected log address through both
registrations. The label tape advances by seven positions, the logical
log by two, and the final return leaves the physical archive unchanged.
The updated tables pass the source, saved-context and set-service checks.
Reading the same address gives the saved context on its historical board.
A nonzero continuation carries its source judgement, scope, funding and
live arguments. A zero continuation has a checked service destination.

Rebuilding the returned argument in the caller's environment and
executing the continuation are separate outstanding steps.

### What does the caller receive?

`Selected.returnInPRA` identifies the saved page by its two consecutive
birth times. Each saved parameter agrees with its translated copy by
the corresponding history edge. This permits rebuilding the argument
at the source formula and receiver environment. The proof also brings
the saved tail forward from its historical board. The resulting context
passes the nested checker, with the returned argument at its head.

`Restart.restartInPRA` reads the caller's key and shelf from the actual
exit queue and computes the resulting branch state. This is a conditional
block theorem. It does not yet show that the controller enters this
block with the required data or chooses the next legal command from
every resulting state.

### Where does the global credit bound come from?

The selected return now needs no comparison between the global budget
and the credit in a copied pair. For a nonzero continuation the original
placement record pays for the requested formula. For a zero continuation
the checked service record pays at the pivot, which has the global
budget. The rank calculation gives the two global bounds directly.
The stronger local bounds still come from the selected pair.

For a nonzero continuation, `Restart.stepInPRA` now recovers the exact
placement, fuel, live environment, scope and source judgement. It also
computes the next branch selection from the exit queue. Zero continuations
retain the classification proved above. The selected entry, the positive
checks needed in the following step and the execution of service
destinations still need integration.

### What if the caller has numerical parameters?

Both insertion holes are independent of the numerical environment by
the checked set-formula scope lemma. The two object arrays agree after
copying. The caller comparison on each denial and closure of the
returned board supply the corresponding comparison on that array with
itself. Combining these facts lets the proof rebuild each denial under
the caller's numerical parameters. The empty-array hypothesis has
therefore been removed from the selected block.

`Prepare.stepInPRA` starts from the selected branch, its source and
positive context checks, scope and level bounds, and a queue computed
by the preparation program. The program decodes the branch and constructs
the exact call using the selected denial. The remaining scheduling
obligation is to issue this queue from the preceding controller update
and to maintain all the entry checks across the other rules.

### Can the caller immediately request another insertion?

The fourth move produces a return packet. Storing that packet as the next
command would consume a turn just to read it. The final update now passes
the packet and the new register directly to the continuation. The label
tape therefore sees the next executable request at the correct time.

`Prepare.scheduleInPRA` proves both queue equations. A zero continuation
passes the packet to a service program whose correctness is still required.
An ordinary continuation selects the branch and prepares an insertion
only on a raw branch with opcode 18. `Prepare.twiceInPRA` composes two
four-move blocks on the same stream. The second block assumes the local
instruction, physical and label checks and level bound. Its
queue and source state follow from the first block. Preserving these local
checks across every return remains open.

### Why are the two edge indices in range?

The denial selected by the insertion instruction compares its source
with the actual target. Its mask comparison checks both endpoints under
one new object binder. On the target side these endpoints occur at
indices j+1 and l+1. Removing the first mask entry shows that j and l
are present in the old environment. `Prepare.scopeInPRA` proves this
without requiring a separate scope assumption on the edge.

### Does the returned evidence still pass both checks?

The caller may use different object indices. The donor and rebuilt
certificates nevertheless certify the same value, so opening the
existential exposes the same witness on each side. Their formula
comparison identifies the conjunctions and the two order atoms. On the
final board, physical transfer supplies the order edges at the caller's
indices. Both checks stop at the denials, even when their children are
nonzero.

`Head.checkInPRA` verifies both checks on the new first entry.
`Head.repeatInPRA` now requires the two alignments only for the saved
tail, along with the next instruction and level bound. Transport of
the saved tail from its historical board is still required.

### Which checks can be made before returning?

`Tail.completeInPRA` derives both alignments on the entire returned
context from the saved alignments at the selected historical board
and the identity checks for archived pages. It uses the actual current
label tape. The page slot gives a positive archive length, and the
controller gives the tape length. These two facts synchronize the labels
with the current archive even though the board is historical.

Two inductions on certificate codes transport the checks for an arbitrary
packet predicate. The caller's unchanged entries use the left side of
the merge. The new first entry uses the separate witness argument above.
The remaining obligation is to maintain the historical checks as records
are created and the archive grows.

### Can an insertion preserve the checks needed for the next insertion?

`Tail.Book.stepInPRA` checks all historical contexts at their own
indexed boards with the current label tape. Every old page slot survives
the seven births. The two new service records have empty contexts, and
the previously checked mixed prefix supplies archive identity. Thus
the final record lookup supplies the saved checks needed for return.

For an ordinary continuation, the conclusion restores the same live
state predicate at time i+4, including the new queue, current context
checks and historical checks. The insertion premise still tests the
instruction and bounds the level of its input. For a zero continuation
the theorem supplies the service queue and records, leaving service
execution to the next proof.

### How does the mixed controller start?

`Tail.Book.zfInPRA` derives its live state at time zero from the ZF
refutation checker. The initial program reads the actual seed register
and routes the selected source command. Equality of the two seed words
transfers the earlier fuel, environment and grade proofs. The initial
record book and both context checks are empty. The proof for a nonempty
tower context still requires its initial witness.

### Does the insertion need a separate height assumption?

The local identity checks allow a roof above the last boundary. Legal
histories exclude it. `Capped.limitInPRA` bounds every live dot by k
for every checked mixed prefix from the specified root. Its arithmetic
induction checks the current board and all pages. A roof reads its
height guard, an insertion inherits the base level, and a copied dot
retains its level. A separate induction handles the numeral batch.

`Tail.Book.insertInPRA` now takes just the live invariant and the
enabled insertion instruction. The order edge supplies a live base.
For an ordinary continuation the theorem restores the same invariant
four moves later. A zero continuation still needs a service handler.

### Can the insertion answer reach a zero continuation?

The selected formula starts with an object binder and a conjunction
whose first child is an order edge. This excludes the number binder
and the three services beginning with a membership test. In the
remaining right insertion service the right child of the inner
conjunction is a denial. Here it is another conjunction, regardless
of the matrix. Thus every possible service disagrees with the key.

Book.progressInPRA uses the checked source and the actual selected
occurrence to exclude zero. From a live state and enabled insertion
it proves all four successive prefix checks and the returned live state.

### What can the Collection instruction recover before drawing?

Its object binder opens to a denial. Every service with an object
binder opens to a conjunction, and the minimum service binds a number.
Collection.checkInPRA therefore rules out a zero caller and recovers
the argument index and the two extra slots of the matrix.

Collection.startInPRA reads the link at this same denial. After the
credit decrement, the cap still covers the target, one extra unit over
the inner denial's required credit, and the charge of the original
matrix via the swap of its first two slots. The moves remain to be proved.

### Which moves does a queued Collection request make?

Collection omits the initial insertion. Its request starts at tag 11
with the current register, so the two pair commands and the return
use the existing controller. Block.traceCollect checks the three
commands and the four register values at exit. Collection.playInPRA
proves both pair results and the legal landing at the selected page
from a live enabled instruction with that request queued. Constructing
the request and restoring the live invariant are separate obligations.

### Does the saved page contain the three dots needed later?

Two pairs alone leave the marker page one dot short when the second
dot is the representative. The actual router now starts instruction
19 with a triple at the selected object, followed by both pairs and
the return. With initial width m and clock h, the representative
is m+2. Page h+4 contains it and its successor. The later marker
page also contains m+4. Collection.runInPRA proves Support.stored
for these pages and checks all four prefixes from the live state
and the instruction alone.

The first roof of the triple has the chosen object's level. Its
edge from that object survives the next roof, the debit and the
first birth of the first pair. Projecting the archived board gives
the predecessor dot and edge. Two debits leave at least two units
of fuel. Collection.runInPRA now also proves Support.Check.read at
the actual archive index. Restoring the live invariant remains open.

### Can the original caller still be found after registration?

The new Collection frame saves the object at offset two and the
clock at offset two. Its argument is the original object index paired
with the matrix. Collection.serviceInPRA checks its support, scope
and origin. Only the second pair creates a service entry.

Collection.recordsInPRA checks the actual tape with seven zero labels
and one new empty context. Collection.historyInPRA transports the
historical context checks through the page extensions and recovers
the nonzero caller at the same address in the enlarged log. The
return still needs to supply the answer and restart the caller.

### Can the service answer use a representative from a different level?

The representative is the last roof of the triple. The second pair
supplies the service key and marker. They have their own level and
archive checks. Collection.treeInPRA derives the representative's
self-agreement from the transported frame and recovers the denial
under the actual credit cap. The mask of the original denial gives
the diagonal test after opening the object binder.

Collection.answerInPRA moves that denial into the caller's extended
environment and binds the transported representative. The result
passes the formula, physical and tree checks. Reading the answer from
the exit packet and restarting the caller remain open.

### What does the controller recover from the exit packet?

Collection.deliverInPRA reads the answer from the actual register
history. Collection.choiceInPRA reads the caller and chooses the
instruction with the extended context. Collection.recoverInPRA
checks the caller site, the restored proof context, its physical
and tree checks, and all historical records. The last obligation
for this branch is routing the output to that choice.

### Can both set instructions share one controller?

The label stored in the exit packet distinguishes the two replies.
Collection stores zero. Insertion stores a nonempty tagged label.
Shared.update reads this field, selects the matching caller, and
routes the next instruction before the following move. The zero
caller exclusions justify ordinary selection in both cases.

Collection.progressInPRA proves both implications for this same
policy. A live state with either enabled instruction passes each
of the next four prefix checks and reaches a live state at time
i + 4. No assumption is made about the next instruction.

### Preserving proof inputs during a unary move

The mixed controller spends one unit of fuel on a pair of roofs
when the selector returns tag 7. Can a proof input still be read
after both pages have been appended? Clocked.reached first proves
by quantifier-free induction that page zero remains available along
every checked mixed prefix from a launch root. Together with the
label count and board identity this gives the synchronization needed
to transport the physical and proof-tree checks through the debit
and each roof. Unary.motionInPRA preserves those checks, the saved
records and the shelf, and gives the exact queue for the next step.
The child deduction still needs its own local verification.

### Which deductions now reach a live child?

Unary.keepInPRA, singleInPRA, freshInPRA and insertedInPRA
restrict the two proof-input lists by the same inclusion. For
unpackInPRA the selected input supplies two children. Reading its
physical and tree checks at the same certificate provides both
checks for each child. The five deductions end at a live state
one move later under the same policy. Their hypotheses include
the appropriate enabled rule and the live parent.

### How does the witness rule retain older inputs?

The witness becomes a new object parameter. Each remaining row
must therefore lift its formula and rebuild its certificate in its
own environment. Guarded.preserve adapts the path induction to
a parametric leaf test. Its two applications preserve the physical
check and the label check. Unary.witnessInPRA opens the selected
certificate, adds the checked child to those lifted rows and
returns a live deduction at the next mixed prefix.

### Can a cut pay for both moves?

Cutting.traceInPRA derives the two checked prefixes from the
enabled cut and the live parent. A single roof consumes one unit,
and the depth bound for the left premise supplies the fuel for
the following pair. The second update packs the resulting registers
in reverse chronological order under tag 6 and decodes that packet
before selecting the next command. Three new pages preserve the
saved book, shelf and both input checks.

### Which board does the cut continuation remember?

The continuation points to the board after the first of the two
paired roofs. Cutting.registrationInPRA computes that index from
the saved pivot and proves that the final archive contains this
board there. It registers the proof of the left premise, its
environment and its input certificates. Both checks use the
saved board with the final archive and the final label list.

### How does the right premise use the continuation?

Cutting.enterInPRA proves that a live parent and an enabled
cut give a live right premise two moves later. The freshly
marked pair supplies the denial certificate. The intermediate
board retains enough fuel for the saved left premise, and the
last board retains enough for the right one. Decoding the tag 6
packet yields the exact extended log and right premise used by
the proof, so no further move is needed to select its command.

### What does a clash recover before the answer is attached?

Returning.clashInPRA handles a selected nonzero continuation.
The live grade and the credit stored with the denial pay for
the travel move. The destination retains the labels, source
records and checked history. The saved context passes both
input checks on the destination board. Attaching the selected
positive proof still requires copying its evidence.

### Which addresses move inside a proof?

At a membership or row test the proof can contain a chain of
tagged points. Each such point has flag zero. Permanent boundaries
have flag one, so shifting every address in this chain agrees with
the board map. Object arguments still use the board map itself,
which fixes the permanent boundaries. Collection.atomInPRA proves
that this operation preserves the local ledger and physical checks
for in-scope arguments.

### Does the same copy work under binders?

Right.Carry.copyInPRA proves both checks for the entire copied
certificate by quantifier-free induction over smaller certificates.
The two branches of a conjunction inherit the same object slots.
An object witness adds a slot. A numerical witness leaves the object
slots unchanged. These facts supply the scope premise at every node.
The receiver can use a different formula and environment, so the
next step must transfer both checks to that representation.

### Can the saved caller use the copied proof?

Returning.receiveInPRA transfers both checks along the path that
rebuilds the certificate in the caller's environment. The physical
diagram transports equalities and membership edges. Coherence of
the labels transports the evidence recorded at the same points.

Returning.attachInPRA applies the two inductions to a clash with a
nonzero continuation. The negative entry supplies the scope and
credit for the positive entry. The proof recovers the caller's
instruction, prepends the returned proof to the saved context and
checks every input. The scheduler still has to select that instruction.

### Which command runs after travel?

Returning.advanceInPRA proves a live-to-live step for a clash with a
nonzero continuation. The update reads the selected key from the
incoming request, builds the resumed call and routes the caller's
instruction using the destination register. The conclusion advances
the clock by one, preserves the log of source instructions and uses
the restored context with its new first proof. The zero continuation
selects a service request and requires a different computation.

### Does the clash move depend on knowing the kind of service?

Service.progressInPRA proves the next prefix check for every enabled
clash in a live state. Both branches use the same driver. A nonzero
continuation restores a live caller. At zero the driver also travels,
copies the argument and transfers it to the saved frame. It retains
the original instruction and the exact request in the next queue.
Service.clashInPRA supplies the classification of the saved entry
and both checks on the returned proof. Processing that request is
the next obligation.

### How does the machine identify the requested service?

Service.routeInPRA reads the queued call and computes a number from
its selected frame. The five values identify regularity, minimum,
left insertion, right insertion and collection, respectively. Each
alternative includes the matching record and its admission conditions.

A minimum reply needs a proof that the offered number is smaller
than the saved bound. The physical and label checks leave arithmetic
comparisons unconstrained. The next step is to preserve the arithmetic
truth check on the nested certificates, including saved contexts.

### Why must a minimum reply name a smaller number?

ArithmeticReturn.receiveInPRA assumes arithmetic checks on the live
and saved contexts. It preserves those checks during a clash with
zero continuation. The copy keeps the number environment and the
numerical witness. Rebuilding for the receiver preserves the closed
arithmetic expression by the caller agreement. The left child of
the returned conjunction therefore proves the strict inequality
for the very number carried by the reply. This places the earlier
denial at the successor of that number in the saved context.
The arithmetic checks must still be established at initialization
and preserved by the other instructions.

### What keeps a saved comparison valid across a cut?

The arithmetic check starts on the empty context and empty archive.
ArithmeticReturn.cutInPRA writes the current checked proofs at the
new source index. The added denial imposes no arithmetic comparison.
ArithmeticReturn.progressInPRA reads the saved proofs at that same
index and restores the arithmetic checks for both clash branches.
This covers the cut and clash instructions. The other instructions
still need preservation proofs.

### Does introducing an object change a numerical comparison?

ArithmeticReturn.witnessInPRA checks the selected child and rebuilds
every older proof under the new object binder. The path comparison
preserves the closed arithmetic expression at each node, including
the witness value for a number binder. The four restriction rules
use the same sublist operation on values and proofs. Unpacking a
conjunction uses the two child checks of the selected proof. All
six deductions preserve the arithmetic checks on the saved archive.

### Insertion and collection

The two source rules resume a saved context after adding entries to the log.
The exported formula can be different from the requested formula. The proof
uses compatibility to inspect its outer constructors and stops at negations.
This gives the arithmetic check on the returned proof. The saved tail comes
from the same reference after one or two log extensions. These lemmas cover
ordinary source transitions. Servicing a pending request is a separate step.

### Building the two terminal certificates

For a conjunction, the selected certificates can have different owners.
FrameChecks proves by path induction that equality of the two environment
components suffices to rebuild each certificate at the common environment.
Synthesis.splitInPRA combines them and retains both the positive and negative
membership facts. Synthesis.instanceInPRA first restores the chosen object
slot and then builds the binder. Both constructions preserve the physical,
ledger and arithmetic checks. Routing the resulting calls is a further step.

### Routing terminal calls

The mixed machine can issue an insertion or a numerical batch between
ordinary steps. MixedDiagonal.diagonalInPRA proves reflexivity along this
actual stream by quantifier-free induction. This supplies the self-edge
required at object instantiation. Synthesis.fireSplitInPRA and
Synthesis.fireInstanceInPRA each advance the checked prefix by one,
restore the arithmetic archive, and give the next live state for a nonzero
continuation. At zero they give the pending request and strict descent
when the selected record is a minimum request.

### Why does a regularity challenge have a legal next move?

The former nested certificate test required a zero pointer on every
saved board. The regularity gate requires the saved pointer to equal
the successor of the candidate. The page identification lemma equates
these pointers, so the former test excluded the very case it had to admit.

The revised pinRule requires zero unless both the continuation is zero
and the frame tag is one. Ordinary returns recover zero from the nonzero
continuation. Other services recover it from the mode. The regularity
gate checks the exact saved candidate, and copying preserves the test.

Service.Regular.stageInPRA starts with the checked source rows, a pending
return and the regularity gate. It extracts both memberships of the same
overlap witness, reads the candidate from the actual saved page and uses
the second membership to justify the next descent. The executable selector
recovers the witness from the returned certificate. The mixed machine
appends the descent to its tape, refills the budget, preserves the records
and retains the request at tag 15. The first membership is available for
renewal. Constructing the initial and renewed offers remains open.
Service.Regular.bypassInPRA passes the four other modes to their handlers.

### Regularity after the refill

Service.Regular.Refill.renewInPRA carries the membership of the smaller
candidate through the physical refill. Service.Regular.Refill.dependenciesInPRA
rebuilds the two inputs of the next offer. The saved denial of minimality
uses only object zero, so the proof changes its second binding while retaining
the original set and the archived pointer data. The second input is the
membership certificate extracted from the overlap reply. Both satisfy the
archive, graph, label and depth checks in the new frame. This prepares
the inputs and leaves the actual drawing of the next offer open.

### Drawing and saving the regularity offer

Service.Regular.Refill.drawInPRA executes the queued pair draw. Its fuel
comes from the refill and the positive budget of the compiled input.
Service.Regular.Refill.saveInPRA saves both proofs at the intermediate
board after the first draw, with the log after both draws. It checks the
physical archive, the labels and the saved depth certificates. Establishing
that the new entry can be called still requires the regularity gate.

### Checking the saved regularity key

Service.Regular.Refill.registerInPRA checks the actual annotation and
reference of the saved offer. The intermediate board retains the pointer
to the new candidate and charges one unit against the pivot's credit.
The gate reads the same candidate from the second slot of the saved frame.
The remaining checks concern the whole extended log and the caller.

### Using the saved regularity entry

Service.Regular.Refill.historyInPRA proves that the extended history
passes the source, safety, book and depth checks. The frame selector
excludes the set operations. The pivot credit pays the cost of the
overlap question. Service.Regular.Refill.issueInPRA also constructs
a callable denial of overlap at the actual new entry. It bounds both
objects by the pre-draw width using the membership edge. Turning that
denial into the positive minimality argument remains a separate step.

### Reconstructing the minimality argument

Service.Regular.Refill.restartInPRA exchanges the two object slots of
the overlap question under the existential binder. The membership edge
and the callable denial of overlap form a positive proof of minimality.
The extended history and that proof, together with the saved denial of
minimality, satisfy Synthesis.inputs three machine steps after the
original call. This statement checks the logical inputs. The controller
still has to select the corresponding request.

### Executing the renewed call

Service.Regular.Refill.dispatchInPRA computes the next request from
the saved register and the queued call. Service.Regular.Refill.fireInPRA
executes it. The incoming call sets the grade to one and the refill and
pair draw preserve it. This supplies the grade check without assuming a
new source deduction. The fourth step returns the ordinary or service
outcome, including the restored depth invariant and the conditional
minimum bound. This handles renewal from a pending regularity call.
The first offer from a source axiom needs its own initialization.

### Initializing a regularity offer

Service.Regular.Initial.performInPRA handles any fixed quoted set slot I
and a variable candidate slot. It takes the two context hits and the
range certificate for I, then rebinds the denial of minimality to slot
zero. The original zero pointer allows the first refill. After that,
Service.Regular.Offer.launchInPRA handles the draw and the minimality
call from the new pair. These theorems still take the machine command
equations as inputs.

### Executing the quoted regularity rule

Service.Regular.Initial.quotedInPRA starts from a live source site,
the depth checks and the code of a checked regularity instruction.
It extracts both hypotheses from the quoted context. The archived
denial certifies the set slot through the masked comparison of the
first membership atom under the binder. No extra range or command
premise is needed. Service.Regular.Initial.fireInPRA executes the
initial refill, the pair draw and the minimality call with the same
controller extensions as renewal. Both indices can vary across the
fixed quoted sites.

### Removing the previous bound in a minimum reply

A reply at bound j supplies both a smaller number i and evidence for A(i).
The evidence still has j in its environment. `Service.Least.descendInPRA`
extracts the strict inequality and rebuilds the evidence without that slot.
The reconstruction preserves the nested table checks at the original
pointers, physical conditions, ledger tests and arithmetic truth checks.
This proves the local descent needed for the next minimum request. The
controller still has to issue that request and retain its saved history.

### Which denial does the next offer use?

`Service.Least.renewInPRA` computes the actual minimum reply and verifies
its positive certificate, provided the saved stack supplies a checked
denial at the successor of the smaller index. The strict inequality is
derived from the reply. `Minimum.NestedAnswer.rejectZero` excludes a reply
at zero, and `first` handles the initial numeral instance. Recovering the
denial and receiver from the controller history remains separate.

### Recovering the two saved rows

`Service.Least.sendInPRA` discharges the denial premise from the saved
context and also recovers the receiver at slot zero. At the smaller index
it changes the literal comparison back to a comparison against the bound
in the number environment. Both reconstructions retain the nested packet
and its saved page evidence.

`Service.Least.resolveInPRA` starts with the checked return and a matching
minimum clause. It aligns the resumed environment, uses the actual stored
values and trees, and verifies the computed reply with certificates for
both sides of the resulting clash. The next controller action still has
to pass those values to the clash handler.

### Producing a new clash request

For a fixed matching body A, `Service.Least.restartInPRA` takes the
previous dispatch outcome and a zero counter on the selected note.
It constructs the two rows required by `Synthesis.inputs` and proves
the output equation for the primitive recursive program reading the
tag-9 request. The program rebuilds the certificate recursively on A.
Selection among matching bodies and the physical command that advances
the controller are separate obligations.

### Selecting a minimum body

`Service.Least.Search.searchInPRA` handles every fixed finite list,
including `Minimum.Gate.catalog`. The program reads the selected note,
source and context from the tag-9 request. It tests entries in order.
On success the proof uses that very entry for both the output equation
and the checked clash inputs. On failure the disjunction of possible
matches reduces to the tail. This needs no uniqueness of matching bodies.
Transferring the selected request to the physical controller remains open.

### Executing the minimum return

`Service.Least.Routing.runInPRA` starts with a dispatch outcome whose
selected note has zero left counter and mode two. The checked routes
supply a matching member of the actual minimum catalog. The controller
computes the next call directly from the saved request. Its update uses
the previous register to reconstruct the same choice as the physical
move. This avoids spending a move just to change the queue.

The proof checks the return at grade one, including the ordinary and
service continuations of the new clash. It gives the passed prefix two
steps after the original clash and retains the selected body's verified
inputs and dispatch outcome. Constructing the initial minimum stack
remains a separate obligation.

### Growing the saved minimum context

`Service.Least.Initial.startInPRA` puts the receiver in the first slot.
`advanceInPRA` takes a fresh checked denial at index j, changes the
environment of every retained certificate and appends the denial with
the comparison against j written literally. This keeps the receiver at
zero and each old denial at its original index. Every stack formula is
negative, so the checked rows also supply the physical, ledger and
arithmetic checks. At length one beyond the starting value,
`prepareInPRA` combines the final denial with the initial instance and
recovers both rows of the first clash. Constructing the fresh denials
during the physical run is still required.

### What suffices to add one physical denial?

`Service.Least.Initial.produceInPRA` constructs a checked denial from two
adjacent linked roofs. It uses the board saved at the marker, checks the
free pointer and both times, and obtains the extra credit unit from the
outer minimum formula. It appends the logical record and verifies the
mode-two gate and all stack checks. The hypotheses still require a
physical supply of the linked pairs and valid rows on the current board.
For starting value j the intended draw supplies j+2 roofs, sharing one
endpoint between successive pairs.

### Drawing the entire row in one move

`Series.Dynamic.legalInPRA` proves that a replayed position with positive
fuel admits a single draw of j + 2 level-zero roofs for any input j.
The induction computes the archive, board and width after each birth
inside the draw. Only the first birth uses the initial flag. The remaining
issue is how the compiler can use each intermediate page.

`Batch.Roofs.adjacentInPRA` certifies the pair at every offset i on
the page just after the second roof is born. The page saved immediately
before that birth contains the first roof and serves as the pivot.
`Roofs.accept` preserves the reserve and identity conditions and
`Roofs.spent` accounts for one fuel unit. Combining these pairs into
one stack of denials requires transport of the earlier entries.

### Building every denial in the minimum stack

`Service.Least.Initial.Iterate.completeInPRA` takes a checked receiver
on the charged board, a free pointer, a live environment, the scope check
and the budget bound. For every index i it constructs the receiver and
i + 1 denials on the board after i + 2 roofs. The primitive recursive
program stores the log, values and proof trees. The induction transports
each earlier certificate across a single birth before using the next pair.
The last step gives the matching row and the synthesis checks for any
label tape. The surrounding controller must still supply the seed,
align the global archives and dispatch the resulting clash.

### The first minimum clash on the controller board

The mixed controller now takes a roof request carrying j. This issues
the single draw of j + 2 roofs and appends one blank label per roof.
The game and the two earlier command forms are unchanged.

`Service.Least.Drawing.clashInPRA` starts from a checked receiver,
a verified positive instance, the archive invariants, a free pointer,
the scope and budget conditions, and the enabled roof request with
j equal to the witness value. The minimum body must belong to the
library catalog. At the actual next controller row, it proves the
fuel and pointer equations, updates the log and saved proofs, and
constructs the two sides of the first clash. The induction uses the
board saved just before each marker. It carries the positive proof
through the same journal updates.

The remaining compiler work includes deriving the request from the
calling instruction and dispatching the clash. This result alone does
not establish uniform replay or reflection.

### Dispatching a minimum instruction

How can a single controller choose the right minimum construction when
different source leaves use different formulas and numerical terms?
The opcode 26 payload already stores both operands. The controller
searches a finite list of pairs collected from the thirteen source trees.
The PRA derivations in `Apart` distinguish unequal operands by reading
constructor tags and projecting subterms. Repeated occurrences of a pair
therefore select the same program. The preceding regularity test passes
the minimum request on to this search.

`Drawing.Route.Unified.fireInPRA` uses the same programs at every reachable
minimum site. Its premises are a live controller state, the deep archive
checks and equality with the site's address. Source validity gives both
context entries. The stored caller supplies the budget through
`originalCost`. The selected programs issue the draw and compute the
continuation from the old register and the queue. The result is the
first clash outcome after the draw. Iteration across arbitrary compiler
states and the reflection reductions remain open.

### What if the scanner supplies no explicit path?

`Drawing.Route.Unified.progressInPRA` now takes a successful numerical
lookup in the original catalogue. It eliminates the address alternatives
inside PRA. At a regularity site the denial's scope gives the object
index bound, so both the minimum and regularity cases use the same live
state and deep archive hypotheses. At other sites the instruction tag
rules out these two cases. The same policy passes the prefix checker
through step i + 2 for minimum and i + 3 for regularity. The conclusion
concerns these prefixes. To continue beyond them the replay proof needs
the successor state, including its archived dependencies.

### How can the returned state be used for induction?

The register in `ReplayRegister` stores the labels and the branch. The
branch contains the program counter, instruction, environment, context,
evidence and saved histories. The next command is recomputed. The
predicate `Replay.state` on this register is quantifier-free. The
packing and unpacking proofs use equality transport on all nine fields.

`Replay.ordinaryInPRA` constructs the next register after a synthesized
return to an ordinary caller. For an ordinary clash in the active
register, the controller's return program computes the new branch.
`Replay.Clash.chainInPRA` iterates this update by PRA induction from
an arbitrary starting time. Its test checks the clash and nonzero
destination at each step. Its conclusion gives both prefix legality
and the complete register invariant. This is conditional on staying in
that instruction class. The other branches still require their own
transitions before induction can apply to a general derivation.

### What happens at the end of an ordinary chain?

The next clash may select a service. `Replay.Call.entryInPRA` recovers
the input checks and the outcome of the clash from the active register,
including the saved numerical comparison used by minimum. The destination
can now be classified without an additional hypothesis on its mode.

`Replay.Call.branchInPRA` proves progress for every enabled clash with
one policy. For a nonzero destination it recovers the active register.
For a service it retains the pending request and distinguishes regularity,
minimum and the remaining set operations. Regularity yields the input
checks and next outcome after the refill and pair draw. Minimum yields
the checked finite alternatives selected by the saved body. The remaining
alternative is exactly the two insertion cases or collection. Their
continuations and uniform iteration across these cases are still open.

### What evidence comes back from a set operation?

`Replay.SetReply.answerInPRA` reads the selected caller and the mode of
the actual queue. For the first insertion hole the existential witness
comes with a membership certificate and a denial of the defining matrix.
For the second it comes with a bounded edge, a proof of the matrix and
a denial of membership. Collection yields a domain member, a second
witness, the matrix at both witnesses and the denial for the proposed
collection. The latter stays in the environment of the first witness.

Each extracted matrix or denial retains the archive, physical, label
and numerical checks at its own subtree. The numerical check comes
from the restored head. These are the inputs to the replies. Their
execution and general iteration remain open.

### What justifies reopening a membership proof?

An insertion label and a bounded edge admit even a zero payload.
`Ticket.weakInPRA` proves this local implication and shows that the
stronger record check rejects that payload. This leaves reachability
of such a state undecided.

`Ticket.reopenInPRA` assumes a checked record tape, agreement of the
records with the labels, board coherence, the point and label lookups,
and a certified left return with a checked seal tree. It recovers the
denial at the current witness and the positive proof of the same matrix
on the recorded board. The seal check retains the images of the recorded
points. The saved proof has a strictly smaller cutoff. Transport to a
common board and preservation of these hypotheses during replay remain open.

### Can the next saved page carry a new insertion record?

`Ticket.blankInPRA` retains all earlier records when appending a page
with a blank record. `Ticket.issueRightInPRA` handles a checked right
return on the board being saved. It extracts the positive subtree,
uses the edge and insertion label to identify its frame, and writes
the proof into the new slot. The resulting tape has the size of the
new archive and the ticket is readable at the old tape length.
The induction in `Seal.ParamKeep` preserves the earlier seal checks
while the archive grows. These results assume the input records and
tree checks. Applying them at the precise controller steps, including
transport across the intervening draws, remains open.

### How does the new ticket answer the denial?

`Ticket.runPairInPRA` carries a checked right return through the two
level-zero roof births. The first page gets a blank record. The second
gets the positive matrix proof on the intermediate board. The marker
history and the two point images identify the ticket on the final
board. `Ticket.opposeInPRA` constructs a checked membership leaf and
recovers its certified denial in the same extended environment.
These deductions start with `rightData` on the board before the births.
The controller must still supply this input, account for the charge
and continue from the resulting clash.

### Does the clash occur on the controller's next board?

`Ticket.continueRightInPRA` starts with the synthesis inputs and
outcome. On the right insertion branch it identifies the page of the
selected denial, reads the stored point there and carries that point
through the actual return. The guarded frame and insertion label give
the object bindings. The proof charges the board and executes the pair
command. On the resulting controller row both the ordinary checks
and the seal checks hold for the two opposing formulas together.

The branch still assumes the pair command, positive fuel, synchronized
record checks and the seal check on the returned tree. The result
does not yet install the next instruction or establish general replay.

### Where does right insertion get its fuel?

A zero address bypasses the ordinary ticket's funding check.
The proof now checks each log entry for positive saved fuel
when the address is zero and the frame has tag four. A copy
references the same log entry. Identity of the saved page gives
the fuel on return. `Credit.birthInPRA` proves that insertion
preserves this check from the five units supplied by ordinary
entry. The issue, first pair and second pair's saved page cost
three units in total.

`Ticket.sendInPRA` selects the pair instruction in mode four and
derives the fuel bound from this log invariant. It advances the
records, book and checked clash on the shared controller.
Preservation of the log and seal invariants throughout replay and
the next instruction after the clash remain open.

### Can another service spoil the saved fuel?

`Credit.servicesInPRA` checks the actual log extensions for
regularity, minimum and collection. The first two frames have
first fields one and two. Both decode to tag zero under the
insertion test. Collection has tag five. None can introduce a
new tag-four obligation. Together with ordinary nonzero entries
and the insertion calculation this supplies the local credit
checks. Their use in the replay induction remains open.

### What does the controller queue after the pair?

The returned proof supplies the witness and the negative subtree.
The register before the draw supplies the two handles for the
positive membership proof. `LaunchPair.execute` reconstructs
these arguments from the controller inputs and builds the
two-entry call through `Synthesis.request`. Its zero-address
test chooses between service and ordinary return. No seal tape
is an input to the program.

`LaunchPair.runInPRA` proves the charged draw and the equality
of the actual successor queue to that call under the mode-four
and archive hypotheses. Establishing the new call's entry
conditions and iterating all cases remain open.

### Does the new call meet the entry conditions?

`LaunchPair.landInPRA` proves that the clash two steps later
is an active call under the same controller. The return sets
the grade to one and the pair preserves it. The saved proof
archive is unchanged. Both literals occur in the two-element
context, and the draw supplies the updated records and book.
The queue equality therefore lets the dispatch proof handle
either address of the new denial.

This closes the local right insertion transition under
`backed`. Establishing that premise whenever a later service
needs it remains part of the general replay proof.

### Which handles may move when the saved proof is copied?

A permanent position projects to a point with flag one. The
flag test alone therefore cannot justify moving a key by the
number of ordinary points on a saved board. The physical copy
fixes permanent positions, while the proof code adds that
number to both handles of a frozen pair.

`MobilePair.issue` proves that the two freshly issued handles
are at least the number of permanent positions. Under this
additional check, `MobilePair.copyInPRA` proves that the
physical and proof copies agree. The marker retains its stamp,
its history ends in the translated key, and both argument
images remain valid. Neither argument needs to be ordinary.
`MobilePair.atomInPRA` applies this calculation to the actual
atomic proof update. Lifting the stronger check through whole
trees and saved records remains open.

### Does the stronger check survive a recursive copy?

`MobilePair.Transport.copyInPRA` checks the complete tree
produced by the level-sensitive copying program. The induction
uses the smaller codes of both children at a pair and the
body at each binder. Scope at the object binder uses the
extended object list. At the number binder the list is
unchanged. The proof keeps the history cutoff fixed.

`MobilePair.Weaken.extractInPRA` recovers the earlier seal
check on the same tree for any parametric proof checker.
The converse is unnecessary. Propagating the stronger check
through saved records and controller returns remains open.

### What survives when a later page is appended?

The stronger archive check uses the index of each saved page
as the cutoff for its stored tree. Extending the archive
preserves the earlier page and the bounds on the frozen pair.
The proof of `MobilePair.Bank.issueInPRA` checks the newly
saved proof before extending its tape, so that proof cannot
refer to the record being issued. Blank rows are handled by
`blankInPRA`.

`MobilePair.Bank.reopenInPRA` reads a left insertion at its
actual point and label. It recovers the positive proof with
a strictly earlier cutoff and retains the stronger check on
the negative subtree at the current cutoff. Transport to a
common frame and integration with the controller remain open.

### Must the caller assume the returned tree is checked?

`MobilePair.Bind.arriveInPRA` starts with the selected positive
tree and archive on the board before a zero-address return.
It checks the physical copy, then rebuilds the tree in the
receiver's frame. Agreement transports the two membership
arguments. The frozen pair itself is unchanged by rebuilding,
so its handle bounds remain valid. The return preserves the
page log, which keeps the archive at the same cutoff.

`MobilePair.Bind.landInPRA` uses this result to reach the next
active call in the right insertion case from the earlier
board. The hypothesis on the incoming archive and selected
tree still has to be propagated through the replay induction.

### Can the next right insertion use the same hypothesis?

`MobilePair.Bind.sustainInPRA` proves this for a mode-four
transition. The first draw appends a blank row. The second
stores the positive matrix proof at the intermediate page,
with its original strict cutoff. Both new handles are ordinary.
The new positive membership proof is the first proof in the
two-entry context, so the selector retrieves exactly the
checked leaf. The next call is active and satisfies the same
incoming archive predicate two steps later, with its updated
labels and tape. Its mode is unrestricted.

The other branches still need their own preservation arguments
before a uniform replay induction is available.

### Can a left insertion find the earlier positive proof?

`MobilePair.Left.recoverInPRA` starts at the active call before
a zero-address return in mode three. The physical return
restores the insertion point. The page archive and diagonal
check follow from the legal prefix. The frame and label then
identify the positive matrix proof at a strictly earlier
cutoff and the checked negative subtree on the current board.
This lookup still needs a legal trip to bring the two proofs
onto a common board.

### Which physical points pay for the second trip?

A permanent position projects to flag one. Thus a projected
flag-zero point comes from a physical entry. `Left.payInPRA`
recovers its exact timestamp and credit. `Left.readInPRA`
also reads the marker's history and the pivot on its original
physical page, using the same timestamp as the proof archive.
`Left.guards` assembles the trip checks given the current
paying point, its physical companion mark and positive budget.
The projection alone does not retain this mark.

### Where can the mark be recovered?

`Left.atBirthInPRA` follows the first companion edge of the
insertion triple through a debit and any fixed series of roof
draws. `Left.restoreInPRA` keeps a saved edge on the restored
board. Given this edge in the selected record, `Left.readyInPRA`
derives the grade-one command guard from the active call and
archive. The marker comes from the returned membership proof
and may differ from the paying companion. It remains to carry
the edge through record selection and execute the command.

### How does selection find the right edge?

The nested denial pointer retains a physical board. The extra
row test checks that board when the denial returns to a left
insertion. `ReserveCheck.selectInPRA` obtains the edge for
the very occurrence picked from the certificate list.
`copyInPRA` preserves the test when the pointer is updated.
`authorizeInPRA` now obtains the command guard from checked
rows without a separate mark hypothesis. The row invariant
must still be established at issuance and maintained through
recursive proof copying.

### Does the check survive a copy of the whole proof?

`ReserveCheck.Transport.copyTreeInPRA` proves this for the
existing level-sensitive copying program. The induction checks
the updated pointer at the root and invokes the earlier results
at both children of a pair or at the child of a witness.
The object case also transports the agreement on the new board.
This preservation proof uses no credit premise. The physical
trip and the other proof checks still have their own credit
requirements.

### Is the mark present in the actual insertion certificate?

`ReserveCheck.buildInPRA` starts with the insertion controller
entry and empty number environment. It follows the first edge
through both registrations. Reframing preserves the pointer
of each denial. Combining these denials with the order evidence
and the object witness gives the recursive mark check on the
compiler's insertion proof code. The proof uses the entry's
actual insertion command. It requires no premise about a mark
on either saved board.

### Does the controller actually take the second trip?

`Left.driveInPRA` starts at an active mode-three call with
zero return address, the incoming archive and checked rows.
The new request program reads the call context and certificate
codes from the queue. It computes the marker and pivot from
the returned proof and the paying pair from the denial frame.
The second transition passes the machine check and produces
the specified merged board, unchanged log, extended tape and
grade one. The next queue is the result of the reply program.
Comparing the two proofs on this board is still required.

### Is there enough credit to copy the denial?

The insertion charge counts two successors above the embedded
formula's requirement. Renaming to the insertion matrix preserves
rank. One successor pays for negation and the other for the
decrease in the trip's credit. The paying point has full credit,
so the copy meets its bound even at equality.
`Left.transferInPRA` obtains the copied negative certificate
on the actual successor board with the moved environment.
The auxiliary checks and comparison with the positive proof
are separate obligations.

### Why do the two environments agree after travel?

Both payment histories list their indices in order. Each saved
parameter lies below both payment positions. The parameter
edges therefore identify its two occurrences, including when
the parameter is permanent. For the witness, the lower edge
uses the marker history. Transitivity then identifies that
image with the copied witness. The insertion matrix skips the
pivot slot, so no comparison of the two pivots is required.

`Left.compareInPRA` proves the matrix comparison and
`Left.realignInPRA` rebuilds the denial in the saved positive
frame on the actual successor board. This uses the proof
archive. A numerical reply program also needs access to the
stored positive certificate.

### How can the reply program find the positive proof?

The frozen membership argument now contains the proof value
and the certificate tree together. The archive checks both
fields at the recorded cutoff. The root of that tree determines
the frame. `Left.useInPRA` checks the two projections against
the archive. `Left.joinInPRA` restores the positive proof,
verifies the two-entry clash context on the merged board and
renews the incoming archive for its selected positive proof.

The mode-three responder reads the pre-trip register and the
queued request. It needs no access to the auxiliary tape.
`Left.Queue.installInPRA` identifies the next queue with the
synthesis request for this clash. Establishing the remaining
machine invariants for dispatch is a separate obligation.

### Does the new request actually start a call?

The second return keeps the page log fixed. Its ordinary command
therefore leaves the labels unchanged, and lookup on each old
page gives the same result. This transfers the records and the
book to the merged board. The return sets the grade to one.
Together these facts discharge the dispatch conditions.
`Left.renewInPRA` gives the next active call and its archive
invariant two steps after the original call. The proof assumes
the incoming reserve check. Its preservation still needs proof.

### Can either return lose a denial's reserved pair?

The guard at a denial depends only on its tag and pointer.
The path induction in `TagReturn` therefore transports it when
the return changes the frame and formula but preserves the tag
and pointer. The induction checks the children at smaller path
addresses and retains the object witness condition.

`ReserveCheck.firstInPRA` carries the selected positive tree
through the first return. For mode three, the object witness
and the right child of its conjunction give the denial.
`ReserveCheck.secondInPRA` checks that denial on the merged
board in the frame of the restored positive proof.
The restored positive proof needs its own reserve check.

### Where is the reserve check for an older proof kept?

Each nonempty tape entry checks the frozen certificate on the
page body stored in that entry. Reflexive object edges use only
the dots and graph. Replacing the archive component by zero
therefore gives a test independent of later page appends.
At lookup, the bank supplies the certificate header and identifies
the original page. The left inclusion into the merge transports
the checked tree.

Under one controller, `ReserveCheck.issueInPRA` (mode four)
and `ReserveCheck.continueInPRA` (mode three) each derive an
active call, its archive, and both reserve checks at the second
successor. The mode-four proof adds a blank and a checked entry.
The mode-three proof keeps the tape and checks both clash rows.
These are conditional transition theorems. The initial state
and the other transitions still need the common invariants.

### Can PRA compute the next replay state?

The replay register packs the clock, the current arguments and
proofs, the continuation, and the archive data into one number.
Its invariant is quantifier-free and commutes with substitution.
`Register.runInPRA` verifies both primitive recursive updates.
For the corresponding insertion branch, the output satisfies
the same register invariant and its clock increases by two.
`Register.passed` extracts the physical prefix check. Branch
selection and other kinds of register still need integration.

### What if a Collection witness lies above the domain?

The original physical insertion used the domain's level.
An unrestricted witness can lie above it. The bridge into the
copied collection set requires a level bound on that witness.
The physical request now uses the last permanent slot at positive
height. Its level is the height itself. At height zero the
request keeps the domain and every level is zero.

`Collection.anchorInPRA` verifies this choice. The logical
packet still names the original domain. `Pages.Collect.extraDomain`
proves the required edge for that domain even when the insertion
uses a different slot. `Collection.runInPRA` checks the modified
request and the archived domain lookup. The later use of the
collection set still requires a separate return argument.

### How does the witness reach the copied collection set?

The first return restores the two marked positions on the saved
page. `Cross.issueInPRA` and `Cross.restoreInPRA` verify their levels,
the edge from the domain and the remaining draw credit. The first
position remembers all earlier parameters. The second position
has maximum level, so the copying rule connects every current
witness to the image of this position.

`Cross.playInPRA` checks a single roof draw followed by a trip
using the first position as pivot. `Cross.linkedInPRA` combines
the two moves with the preceding return and checks the resulting
edges and agreements on the actual board. Its premises include
the archived record, command equations, board closure, an input
edge, a live witness and an earlier parameter. The proof still
needs the controller to maintain these premises and the logical
argument that combines the matrix with the copied denial.

### Which credit does a copied denial remember?

Copying can reduce the current credit. The pivot on the saved
page retains the original budget. The row check reads that pivot
and tests the two positions against its credit. This makes the
test independent of later changes to the current endpoints.

`Cross.Check.birthInPRA` proves the check for the mode-five note.
`Cross.Check.copyInPRA` and `Cross.Check.Transport.copyTreeInPRA`
carry it through pointer and certificate copying. At an active
call, `Cross.Check.callInPRA` recovers the saved record and board
closure from checked rows and the existing link. Executing the
two moves still requires the controller to emit their commands.

### How does the controller find the pivot after drawing?

The mode-five branch draws a single roof. Queue tag 18 saves
the previous register alongside the request. Its instruction
field is zero, so the minimum search cannot intercept the trip.
The controller reads the marker position from the width of the
previous debited board and the pivot from the selected frame.

`Cross.Driver.runInPRA` supplies both commands.
`Cross.Answer.runInPRA` derives the membership edge from the
returned answer and checks that its domain is the one saved in
the frame. It proves the required witness edge and agreement
for the input and every indexed parameter on the resulting
board. This step assumes an active mode-five call with checked
rows. It leaves the assembly of the next logical clash open.

### Which objects must agree for the new clash?

The retained matrix keeps its witness and input. Its formula skips
the collection slot, so replacing just that slot needs no comparison
between the two roofs. The copied denial instead compares the input
and all earlier parameters with their images. Its collection slot
already contains the receiving roof. Neither comparison identifies
the witness with its image.

`Cross.Answer.prepareInPRA` verifies both comparisons and the
membership certificate at the actual copied roof. The two
comparisons use the explicit formula for the joined board.
`Cross.Answer.assembleInPRA` constructs the existential proof from
that membership and a matrix certificate in the receiving frame.
Transporting the certificates and queuing the clash are separate
obligations.

### Can the controller issue the next clash?

`Cross.Answer.Queue.resultInPRA` starts with an active mode-five
call, its left-branch test, the stored history checks and the
checked Collection rows. It checks the first return, roof draw
and second return. It proves that the controller queues exactly
the new pair of certificates and that these satisfy
`Synthesis.ready` and `MobilePair.Bind.before` with one blank
entry appended to the labels and history tape.

The proof uses the original charge for the matrix. Adding the
membership conjunct and the existential binder leaves its rank
unchanged, so the decreased credit pays for copying the denial.
The positive certificate stays on the restored side.

The global induction must still carry the row checks into the
next call and through the other controller transitions.

### Returning to the controller after Collection

`Cross.Answer.Queue.resumeInPRA` carries the record book through the draw
and travel, then installs the clash as an active call three steps after
the original call. The label and witness tapes each gain one blank cell.

`Cross.Check.continueInPRA` and `Cross.Check.bothInPRA` preserve both
the insertion and Collection checks across the mode 3 and 4 returns.
The mode 4 draw saves the checked matrix on the witness tape. Mode 3
recovers it from that particular cell and transports the denial separately.
The following result extends these two checks to the mode 5 return.

### One program for the three set replies

`Cross.Answer.Queue.dispatchInPRA` proves that a single primitive recursive
program updates the auxiliary register on left-zero calls in modes 3, 4
and 5. It preserves both certificate checks and the witness tape invariant.
The clock increases by two in modes 3 and 4 and by three in mode 5.
The conclusion gives a common lower bound of two and a live successor.

For mode 5 the matrix stays on the saved side, while the denial is
copied and rebuilt. The two transports use separate environment
comparisons. The new positive tree combines a roof membership leaf and
the transported matrix before introducing its object witness.

The branch hypothesis applies to the current call only. A general
finite-prefix proof still needs the other transitions and initialization.

### Iterating set replies up to a requested prefix

`Cross.Answer.Queue.segmentInPRA` starts from any live call. Its primitive
recursive loop takes a requested prefix length and freezes at the first
call outside the three set replies. Quantifier-free induction proves that
the resulting register is live. If the requested physical prefix fails,
the register gives an ordinary resumption, a regular return, or a minimum
return. This conclusion uses the checked routes of the actual call.
It requires no hypothesis about the modes of intermediate calls.

The remaining replay argument must handle these exits and supply the
initial register from the checked proof.

### Returning the selected proof at every exit

`Cross.Answer.Queue.frontInPRA` covers calls with either value of the
zero test on the left instruction. In the ordinary case it recovers the
actual link and environment comparison from the armed queue. It uses
these to return the selected proof with the mobile witness check, both
row checks and both tape checks.

`handoffInPRA` combines this with bounded iteration. At the final
register the physical play passes through the next step, even if the
requested prefix is longer. The checks on the returned head still need
to be combined with those on the saved context when execution resumes.

### Recovering the saved context

`Cross.Vault.restoreInPRA` restores all three checks on the returned
head and every row of the saved context. The extra hypothesis scans the
shelf by physical position, so duplicate formulas are checked separately.
It uses the saved page named by the corresponding log entry. The proof
transports that page to the saved side of the actual paste, then inserts
the returned head. The scan has an empty case and an append rule.
Its preservation through the whole controller remains to be established.

### Preserving the saved context through repeated set replies

`Cross.Vault.chainInPRA` proves that the same bounded loop preserves
the stronger shelf scan for every iteration. Mode 3 keeps the archive
unchanged. Mode 4 appends two pages and stores the new witness. Mode 5
appends one page and a blank cell. Earlier rows retain their page indices.
At the final call the proof restores the head and tail together, even
when the loop has already stopped on another kind of call.

The remaining tasks include extending this invariant through ordinary
deductions, regular and minimum service, and deriving it at initialization.

### Connecting ordinary deductions to set replies

`Cross.Vault.Branch.routeInPRA` takes a packed deduction state at an
enabled clash. The actual queued command determines the call, and the
bounded set-reply loop retains the saved context. When the final call
returns to a nonzero instruction, a primitive recursive program supplies
the next packed deduction state, including the witness tape and the full
context checks. Its physical clock has advanced at least one step.
For a zero instruction the theorem retains the service alternatives of
`handoffInPRA`. It does not assert that every clash returns ordinarily.

### Regularity and the two draws

`Cross.Vault.Refill.saveInPRA` carries the two capture checks and the
mobile tree through both draws. The first board supplies the new saved
entry. The second supplies the live context. Both use the enlarged tapes.
The separate construction of these rows retains the inherited denial's
pointer and extracts the membership ticket from the returned proof.

`Cross.Vault.Refill.resetInPRA` obtains the strengthened dependency
context at the reset board from a dual call with a checked archive,
the regularity tag, returned membership and the two reset equations.
It recovers the denial from slot zero of the saved tail before inserting
the returned head. Synchronization follows from the reached history.

`Cross.Vault.Refill.drawInPRA` takes the checked pair at the reset
board through both draws and constructs the next checked clash. It
retains old proof tickets at their original cutoffs, extends the log
bound of archived trees, and verifies the funding condition for the
new regularity entry. The second dependency supplies the membership
ticket at the final board. The diagonal supplies self-agreement.

`Cross.Vault.Refill.resumeInPRA` closes the mode-one branch. From
the checked register and archive, zero left count and regularity mode,
it returns a checked register after the return, reset and pair draw.
The origin is unchanged. Both proof guards, both tapes and the
archived contexts are available to the next call.

`Cross.Vault.Refill.runInPRA` checks the binary primitive recursive
program on a packed register. At mode one with zero left count it
advances the clock by three and preserves the entire register invariant.

### Minimum requests

At a minimum return the physical queue stores the previous request.
The controller selects the next request while computing its action.
The register therefore accepts either the literal queued request or
the checked action and update equations for the redirected request.
Both alternatives yield the same arrival and ordinary return laws.

`Cross.Vault.Lower.Select.prepareInPRA` proves that the auxiliary
register program and the physical controller select the same first
matching formula in the catalog. The proof splits on each test in order.
The empty catalog contradicts the existence of a match.

`Cross.Vault.Lower.runInPRA` proves that the selected minimum
request advances the clock by one and restores the full register.
In the returned proof the left child certifies the strict decrease.
The right child supplies evidence after the old numerical bound is
removed. Membership tickets retain their endpoints. The two denial
pointers come from slots zero and one past the returned number.

### All five returns

`Cross.Vault.ServiceLoop.routeInPRA` starts at a checked deduction
with an enabled clash. Its primitive recursive program takes a requested
length and runs the service loop for that many iterations. Every active
iteration advances the physical clock. The first ordinary return freezes
the loop. If the requested prefix has not already passed, the program
therefore supplies a checked deduction at a strictly later clock.
The proof uses quantifier-free induction on the iteration count and
requires no assumption that the service loop eventually returns.

### Consecutive clashes

`Cross.Vault.Outer.cascadeInPRA` iterates the five-mode dispatcher.
If the requested prefix is still missing, the result is a checked
non-clash branch whose clock is at least the starting clock. The
induction counts outer calls, each of which strictly advances the clock
or supplies the prefix. The separate `prefixProof` construction still
requires a dispatcher and proofs of progress for the non-clash rules.

### Restricting the active context

The three deductions `Outer.keepInPRA`, `Outer.singleInPRA` and
`Outer.freshInPRA` use the same primitive recursive program `reduceCode`.
It adds two blank tape entries, keeps the log and shelf intact and
selects matching values and certificates for the smaller context. The
proof transports the archived rows across both new pages before it
restricts the active rows. Each accepted restriction advances the clock
by one under the installed service policy.

### Iterating mixed deductions

`Outer.unpackInPRA` splits a conjunction into two context rows while
preserving the environment of each child. `Outer.Handler.first` combines
two partial dispatchers with priority on the left. Its proof checks
that a declined combined test excludes both alternatives.

`Handler.residualInPRA` and `Handler.excludeInPRA` apply to the same
loop. Set the depth parameter to 32 to cover all Keep indices in
`ReplaceCases`. If the prefix is missing, the loop ends at a checked
branch that admits none of those indices, Single, Fresh.keep, unpack
or clash. This leaves the other source rules to handle.

### Opening a witness under a binder

The witness step changes the environment of every retained row. The
PRA path induction in `TagBinding.rebuildValid` transports each packet
check by equality of outer tags. The mobile checks also require equality
of the two object values at membership atoms. `Outer.entryLift` uses
the direction of the reindexing to obtain both equalities.

`Outer.Handler.unaryInPRA` adds witness opening and deletion of the
second context entry to the loop at depth 32. For the Replace scanner,
`Handler.casesAt` reduces a proof at the resulting branch to arithmetic
stock cases and the remaining alternatives in `Handler.pending`.
These include cut, splitting, instantiation and terminal rules.

### Saving the left premise of a cut

`Outer.Cut.cutInPRA` advances the input clock twice. The first move
draws one roof. The second draws two pages, with the middle board
recorded for the saved left premise. The left premise has a checked
proof code, so the new denial cannot select a special service. Its
stored context is checked at the saved board and the active context at
the final board. The executable decoder resumes the right premise.

`Handler.cutLoopInPRA` incorporates this transition in the same loop
as the unary rules and clashes. `Handler.cutCases` eliminates cut
from the remaining branch obligations.

### Split and instantiation

Both rules construct a new context before entering the service loop.
`Invoke.launch` checks the newly constructed input rows while retaining
the original branch as the return address. For splitting, it rechecks
both children at a common environment. For instantiation, it transports
the certificate through substitution and uses the diagonal at the
selected object. `Invoke.executeInPRA` covers both modes.

`Handler.logicalInPRA` iterates the resulting dispatcher for the
Replace scanner. Under a missing-prefix hypothesis it reaches a checked
branch. `Handler.logicalCases` reduces further deductions there to the
arithmetic stock and the alternatives in `pendingLeaf`, including the
two book gates. It does not yet establish a contradiction at every
such branch.

### Passing from the ordinary scanner to the tower scanner

A wrapper can have a child accepted through a quotation path. Testing
the child with the ordinary scanner alone would miss that transition.
`Read.gate` instead checks the instruction, context inclusion, and
the child under the active scanner. This covers all thirteen fixed
book wrappers, including the two saved replacement proofs.

`Scan.towerInPRA` uses the same scanner for the active branch and its
saved log. The loop combines the direct restriction test with cut,
clash, unpack, witness, split and instantiation. `Scan.after` reduces
a deduction under the missing-prefix hypothesis to four families of
cases at its final branch. These are arithmetic stock, six terminal
rules, the library catalogue and the paths in the finite tower proof.
The case proofs are still required.

### Quoted logical and object rules

Both books now supply the same checked site interface. Every reachable
ordinary logical or object rule forces one of the scanner gates, including
instantiation with a normalized clash child. Object renaming commutes with
quotation for all twelve formula constructors. A numerical quantifier
keeps the object depth fixed, and a row renames only its object field.
These are Lean constructions of PRA deductions at each fixed site.
Numerical quantifier and terminal sites still require separate handlers.

### Numerical branch dispatch

The numerical witness and instance addresses now yield their exact
membership and child facts in PRA. For both opcodes the scheduler leaves
the original branch queued. The installed policy passes the old register
to the remaining action program and supplies both registers to its reply
program. The forwarding theorem excludes regularity and least search.
The two passed programs still need their numerical implementations and
invariant preservation proofs.

### Numerical witness certificates

The paired draw now advances records and saved books at either numeric
opcode. For each fixed context the witness reply program rebuilds the
certificates at the extended numeric environment. Its row proof uses an
inverse substitution cancelling the variable shift. The proof handles
different owner codes with equal projections and preserves both packet
checks, mobile seals, physical checks, tree checks and arithmetic checks.

The revised width checker follows the numerical witness at unchanged
object depth. The replay loop now handles numerical witnesses and
instances throughout the ordinary books and the tower. A second table
handles the source arithmetic stock. Each successful arithmetic lookup
either launches the requested service or rules out the current state
by the checked equations.

The combined catalogue includes the source stock, the tower at the
chosen height and all thirteen ordinary roots. A path induction keeps
the context of each reachable calculation, row equality or nonzero
test. The resolver excludes all three constructors and passes the
original path to the remaining terminal cases.

The graph table covers the seven quoted rules for order, equality and
membership. The last birth of the pair draw supplies a saturated board
and its diagonal. Equality transport moves the physical endpoints of
a membership certificate and preserves its saved ticket. The proof
checks both the subject and container replacements.

The source scanner reads the endpoints from the active instruction.
The direct transitivity and edge handlers use those endpoints in both
the request and its proof. Four source branches remain.

For the predecessor rule, the reply and the replay program evaluate
the same term in the current numerical environment. At zero the reply
carries an atomic equality. Otherwise it carries a predecessor witness
with an equality check in the extended environment. The two gap rules
convert between strict comparison and a witnessed difference.

For a member of a bank or a row, the handler takes the witness
from the membership evidence at that occurrence. A row also requires
a strict bound on the witness. The proof reads the bound from the
checked row and membership entries and verifies both conjuncts in
the extended environment.

A common roof must reach both requested objects, even when either
lies above level zero. The handler draws its pair at level k and
takes the second roof. It reads the two old slots from the denial
under the object binder, applies the level bound on the intermediate
board and verifies both edges. Source and quoted common roofs use
this same handler.

How does a bank remain available when a trip moves its index?
The [label tape](TimeTravelZF/BoundaryTableNestedLabelTape.lean)
records the initial insert at tick two. The
[board search](TimeTravelZF/BoundaryTableNestedBankSearch.lean)
tests both the flag and the tick. Its PRA proof starts with a hit at
an arbitrary index and extends the scan to the full width. A trip
transports a hit from the current board. This gives
[a witness after every passing prefix](TimeTravelZF/BoundaryTableNestedBankRun.lean).
The [bank handler](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterBankHandler.lean)
uses the resulting board after a pair draw. The scanner and quoted
bank requests share the same reply, even when the quoted denial is
farther down the context. The source cases left are insertion and
collection.

When a later request names a bank, a different copy can have the
same birth time. The [archive invariant](TimeTravelZF/BoundaryTableNestedBankSpanRun.lean)
keeps the two supports immediately before every tick-two insert on
every saved board. It treats the restored and shifted copies separately.
The [row construction](TimeTravelZF/BoundaryTableNestedBankSpanSupply.lean)
then gives an edge to the specified insert. Ordinary insertions now
write either zero or a set label, preserving canonical set labels.
The [label invariant](TimeTravelZF/BoundaryTableNestedBankOnly.lean)
therefore locates every bank label at tick two. This discharges the
uniqueness premise of the row construction.

The [row replay rule](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossRowRun.lean)
preserves the branch guards, the source log and the saved proofs through
a row of arbitrary numerical height. Its PRA induction appends one numbered
label and one blank continuation slot per birth. The
[bank supply handler](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSupplyHandler.lean)
uses the initial width to locate the last point of the row on the new
board. It returns the witness and checks the membership edge to the
requested bank after extending the object environment. The
[catalogue](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSupplyResolve.lean)
now covers quoted opcode 23.

For a subsequent request below a row, a matching birth time alone does
not justify an edge to the requested copy. The
[physical row certificate](TimeTravelZF/BoundaryTableNestedBankRowAnchor.lean)
survives a right shift and gives the edge under the board hypotheses.
The [history induction](TimeTravelZF/BoundaryTableNestedBankRowHistory.lean)
checks this certificate at every row on the current and saved boards.
For a saved board the label tape may have grown. Its old time stamps
are still in range, so the longer tape agrees at every point on that
board. When a return combines two boards, points on the left keep their
positions and each copied row on the right shifts as a whole.

The [smaller-row handler](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterUpAnswer.lean)
reads the requested point and height from the premise. It reconstructs
the path there and uses the strict inequality in the arithmetic context
to select the lower member. This covers quoted opcode 25.

The [regularity handler](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterRegHandler.lean)
uses two ticks for opcode 20. Resetting the marked point preserves the
archive and the membership edge. Reframing the denial preserves the
pointer checked by both reservation tests. The following pair draw saves
these two premises together and starts the regularity service. The
[catalogue proof](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterRegResolve.lean)
leaves insertion failures, collection and least number as quoted cases.
Source insertion and collection remain open.

For least number the [journal induction](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterMinInduction.lean)
checks each denial twice. The current snapshot supports its use now.
The page saved by the next marker supports its later recovery.
The [landing proof](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterMinLanding.lean)
recovers the original positive instance after the draws. The
[handler](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterMinHandler.lean)
then combines it with the last trial denial and the receiver.
The [resolver](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterMinResolve.lean)
covers the thirteen fixed books. [BoundaryLimited](TimeTravelZF/BoundaryLimited.lean)
constructs a derivation of the tower sequent in which every least-number
request uses the bank failure predicate with one of two variable slots.
The compiler uses this derivation directly. The
[coverage proof](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSetRequests.lean)
follows each request through lowering and checks membership in both tables.

The insertion and collection handlers each advance the physical clock by
four moves. Both preserve the two reserve checks on the returned proof.
Insertion checks the two marked pages separately. Collection checks the
saved trigger at the intermediate page. In both cases the proof is
transported to the caller using independence from the numerical
environment. The source environment may contain number parameters.
The two closed handler laws are audited in `Audit.lean`.

`SetBirth.prefixInPRA` combines the handlers with the dispatch tables.
For any fixed k and initialization program, given the syntactic proof
`TowerCovered k`, it constructs a closed PRA derivation. Its conclusion
says that any guarded branch implies acceptance of every finite prefix
of the specified physical policy. The proof handles source leaves by
changing scanners and quoted leaves by reconstructing the key membership
tests from the checked site. The default reply and residual command are
both zero programs. `SetBirth.replayInPRA` discharges coverage for all k.
The physical count k uses book index k.pred because the book indexed by
j proves the tower sequent for j+1 permanent boundaries.

At zero boundaries the direct initialization gives `Start.zeroPrefixes`
and `Start.zeroConsistency`. For [Π₁ reflection](TimeTravelZF/BoundaryPiOne.lean)
the cut keeps the same tower context on both sides. The left script
introduces the counterexamples and returns to the original proof at its
saved denial. This gives `Universal.fromConsistency` for any boundary
count and `Universal.zeroPiOne` from the zero-boundary stopping instance.

For a positive count, [the initialization proof](TimeTravelZF/BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedPositive.lean)
builds the singleton context from one fixed input program. It checks the
same certificate tree against the physical, arithmetic and reserve tests.
The remaining premise `Loaded.obligations` asks for a checked archive
and level data, including the local roof and collection responses. The
positive-count stopping reduction remains conditional on that premise.

For each of the `j+1` boundaries, `Loaded.Journal.plan j` saves one local
roof request and one collection request. Their ranks fit the initial
cut budget. The closed PRA proof `Journal.auditInPRA` checks storage,
funding and the geometry of every level, and proves that the existing
five-mode dispatcher rejects the last collection record. Thus this
particular plan cannot supply the required archive until the dispatcher
also handles boundary requests.

`Permit.rootInPRA` verifies the entire initial checklist for this plan
with an extended destination test. Setting the test back to the original
one gives definitionally the old checklist (`Permit.original`).
`Permit.choiceInPRA` recovers the pivot credit at lookup and separates
the two new request shapes from the legacy case. Neither new shape can
serve as an ordinary insertion or collection key. Collection still
needs two nested denials for the function and bound requests.

`Zone.orderedInPRA` proves the region invariant along every checked
mixed history by quantifier-free induction, including numerical batches
and variable-length roof batches. For mode 6, `Permit.emitInPRA` reads
the slot from the selected record, even when the incoming edge refers
to a copied environment. Given a live draw counter and dispatch to
this ticket, the next move passes the verifier and places a fresh roof
strictly between the challenger and the saved boundary.

`Permit.initialInPRA` now allows arbitrary emission and response programs.
`Permit.driveInPRA` derives the level-specific command from the actual
queued request under the extended driver. It preserves the archive,
current proof rows, arithmetic checks and both reserve tapes across
the draw. The queued argument list can differ from the transported
context. Its hypotheses still require a funded request with the
incoming edge and a live draw counter.

The extended test also checks positive fuel on the saved page.
`Permit.activateInPRA` recovers that fuel after time travel, opens the
returned existential proof and extracts both its edge to the permanent
slot and its certified denial. It covers modes 6 and 7. For mode 6,
`Permit.twoMovesInPRA` proves that a queued call with checked proof
data returns and then draws the local roof. The edge, restored fuel
and second command are conclusions of this proof.

`Permit.restartInPRA` constructs the higher-roof witness from the two
edges and the roof flag, transports the returned denial across the draw,
and certifies the two rows together. The denial has a nonzero address.

`Permit.finishInPRA` now computes and writes that queue. The update
reads the register saved just before the draw so that the old width
names the new witness. Starting with the waiting call, it proves the
two legal moves, the two checked proof rows, the nonzero continuation
address and the exact next queue. The proof still needs integration
with the global service loop.

The roof return now preserves the two reserve tests, saved vault,
funding and grade. `resumeRoofInPRA` computes the ordinary call in the
queue after both moves. Its premise includes the guards of the incoming
context. The proof rules out a special address for the received denial
before transporting that singleton across the draw.

For collection, `Collect.receiveInPRA` transports both reserve checks
to the actual double denial. `Collect.certifyQ` builds the intermediate
roof proof given a checked denial of the counterexample. The projections
in `Collect.exposeCounter` separate the graph witness under two binders
from the denial under one. Issuing and funding the two later calls and
executing the final paste remain open.

A separate primitive recursive scan checks collection reserves on the
physical saved boards. The saved pivot fixes the page index even when
the live markers have moved. The scan survives log extension with a
checked entry, archive growth and time travel. `Collect.planRootInPRA`
checks it on the initial records. `Collect.prepareInPRA` uses it to
recover at least four fuel units after the first collection return.

The first follow-up is now constructed by `Collect.issueGraphInPRA`.
Mode 7 issues the physical pair command. Its saved page supplies three
units of fuel, the domain edge and the permanent boundary. The resulting
mode 8 denial has a checked tree and journal entry. The second follow-up
has a conditional constructor. Its clock comes from the physical reserve
dot, since the generic callback frame has a zero key.

The dispatcher recognizes the two later collection formulas. Theorems
`GraphReply.resumeInPRA` and `GraphReply.resumeRoofInPRA` use the same
command and response programs. They check the actual next queue,
the physical page scan, both guards and the grade for modes 7 and 6.
The first collection denial is ordinary because its argument is a
negation, while no special handler takes a negation as input.
Executing the newly registered graph callback is a separate obligation.

The object-language proofs takeGraphInPRA and takeCounterInPRA recover the
saved domain or roof pair on the restored board. They project the incoming
tree and verify the singleton denial queue. The next draws remain open.

LocalPair.issueInPRA now verifies the two commands after graph selection
given their instruction equations. The first draws two roofs at the recovered
boundary level. The second draws a registration pair at zero and preserves
the first pair on its saved page. Controller equations and replay remain open.

LocalPair.protectInPRA assembles the positive rawQ witness from the
registered denial and proves that its roof and strict edge survive both
draws. The resulting two-entry context contains the original negative
proof and the new positive proof in the same object environment.

LocalPair.resumeInPRA discharges both instruction equations. The controller
reads the saved level, draws the local pair and computes a tagged continuation
from the old and new registers. The level-zero registration draw then returns
the exact synthesis request with the extended journal. This local handler
still needs integration with the other service cases and the mode-nine return.

CounterReturn.executeInPRA now verifies the mode-nine draw and travel from
a waiting call. The controller reserves tag 18 for travel and tag 19 for
level-zero registration. The return establishes agreement at the input
and a physical edge from the witness to the copied roof at the saved level.
Transporting the graph and denial into one new context remains to be proved.

CounterReturn.pairedInPRA now proves both sides in the same recipient frame.
The graph reads only slots 1, 0 and 3, so replacing the roof in slot 2
preserves it. The denial uses agreement of the copied input, roof and
parameters. Both certificates satisfy all five checks in Loaded.valid.
The pending work is to reconnect the resulting call to the replay loop.

CounterReturn.resumeInPRA constructs the next request, validates both rows,
restores the records and page tests, and verifies its grade. The update
distinguishes the mode-nine and legacy mode-five packets by the saved request.
Global iteration over all the services remains open.

The four positive-boundary services now share a single pair of physical
controllers. `Collect.Shared.advanceInPRA` proves that each waiting mode
from 6 through 9 returns to the same request invariant with its updated
journal, certificates and clock.

The packed register now has a quantifier-free invariant and a binary
primitive recursive update. `Collect.Shared.dispatchInPRA` proves strict
clock growth and preservation whenever one of the four tests succeeds.
The fallback for ordinary requests remains to be proved.

The classification part of that fallback is now verified.
`Collect.Shared.Stretch.segmentInPRA` iterates the four boundary services
by quantifier-free induction. For each requested length the resulting
register is valid. If the prefix check fails, all four boundary tests
have failed and a waiting request satisfies the original five-mode
classification. Resuming the ordinary services on mixed journals remains open.

For a waiting ordinary request, `Collect.Shared.landInPRA` verifies the
first trip, saved page and transferred proof tree. In mode one,
`Collect.Shared.Pin.regularInPRA` also verifies the refill and pair draw
under the same policy, with the dependency proofs and actual queue.
`Collect.Shared.Pin.runInPRA` verifies the next request.
It checks the new ordinary entry against the combined gate and page test,
restores the saved proofs and credit information, and verifies that the
existing regularity program advances the clock and restores the shared
register invariant.

Minimum can send its reply directly to the next controller. The register
therefore accepts either an actual queue equality or the two controller
equations together with the computed request. `dispatchEither` proves
that both lead to the same pending service after one trip.
`Collect.Shared.MinimumStep.runInPRA` verifies the minimum step using
the existing search program. The joint segment induction covers modes
one, two and six through nine. Modes three through five remain open.

After the segment, `Collect.Shared.Reentry.runInPRA` proves that if
the requested prefix check fails and none of modes three through five
is waiting, a trip restores a checked source branch. This includes its
local proof site, the restored vault and pages, and the physical router
command, for both direct and redirected requests.

The shared controller now issues the three remaining service commands.
The left insertion proof follows the physical return, reconstructs the
contradictory pair and verifies both reserve checks. The right insertion
proof recovers its ticket after the pair draw. Collection recovers its
answer and routes the held request past the counter test. These are local
steps toward the three outstanding replay cases.

Both insertion cases now return to the shared controller. Each closed
PRA derivation advances the clock twice. On the left, the copied denial
is mobile because its outer formula is negative. On the right, the
two new pages carry the saved tape and the proof of the literal through
the draw. The updated state checks both entries of the conflicting pair.

The shared waiting loop covers all nine modes. Collection draws a roof
and returns to the saved branch, preserving the two conflicting proofs
and their guards. Quantifier-free induction proves that, from any ready
state, a failed length-j prefix check forces the loop to reach an ordinary
proof branch by iteration j. No assumption on the remaining mode is needed.
The ordinary branch continuation remains a separate obligation.

For the clash rule the branch continuation is now verified. The branch
register retains the mixed journal and page checks. The proof launches
the waiting loop, proves its clock never decreases, and repacks the
returned branch. Under failure of the requested prefix check, the new
branch has a strictly larger clock.

The mixed branch dispatcher now composes partial handlers and iterates
their union by quantifier-free induction. For an ordinary branch request,
the new controller computes the same action and next queue as the old
instruction tables on the current physical registers. The Minimum lookup
is installed in the ordinary tails. The comparison is local to that
request and does not identify the two histories.

For numerical quantifiers, a pair draw preserves the journal and its
page checks. The witness rule enters its child with an extended numerical
environment. The instance rule starts the verified waiting loop. The
dispatcher combines both with clash and any verified base entry. The
coverage lemmas use the existing library and tower catalogues at scanner
index k.pred. Other quoted rules still need their handlers.

The mixed controller now handles graph instructions 10–16, the direct
transitivity and edge tests, and leaf instructions 22, 24, 27, 29 and
30–32. The graph handlers recover physical validity and the diagonal
condition from the same two-column move that extends the proof records.

The upward row rule obtains row access from the post-move tape.
The common roof and fresh bank rules use the pair construction at
level k. The former reads both endpoints from the incoming denial.
The latter uses the bank point in the new board.

For instruction 23, quantifier-free induction preserves the journal,
store and book through a variable number of page writes. Preservation
of the old page slots transfers the collection checks. The resulting
row and its proof enter the shared controller together.

Instruction 20 checks the reset and the following pair draw. It
transports the old page checks across the reset, verifies the new
regularity record and returns to the shared controller after two moves.

For instruction 26 a single quantifier-free induction carries the
minimum journal, its page checks and the evidence for the stored
formulas. The handler reads the original budget from the chosen
denial and uses the same journal for the command and the reply.

The mixed catalogue combines the checked leaf handlers. Once the
structural scan has failed, Catalogue.resolve reduces coverage to
the two set instructions, both at source sites and inside quoted
trees. Its minimum lookup hypothesis is explicit.

The positive-boundary controller now checks the structural instructions,
including the roof and pair moves of Cut. Both moves preserve the checks
on previously saved pages. The new left proof has a nonzero address,
so appending it preserves the conditions for saved services. The combined
prefix deduction in `Catalogue.inPRA` requires minimum coverage and two
handlers with specified gates for insertion and collection. These handler
obligations refer to the same physical controller as the other instructions.

For every positive boundary count, `Positive.start` checks the initial
register directly from the contradiction checker. The controller uses
the preceding tower index and the journal containing both services at
each boundary. `Positive.allPrefixes`, `sound` and `piOne` discharge the
lookup and startup premises. They still take `Positive.Handlers`, the two
set instructions for this particular controller, as a Lean argument.

`Positive.handlers` now supplies both instructions. An insertion appends
services 3 and 4, and a collection appends service 5. Each preserves the
page conditions on older entries. The proof of caller selection excludes
the additional services by comparing the actual formulas. In the closest
case, stripping the outer existential, negation and inner existential
leaves different tags in the first conjunct. `Specialize` reuses the
previous proofs by substituting the new security operations in both
their types and their proof terms. Lean checks each resulting declaration
in the kernel.

## The game with permanent boundaries

[InaccessibleGame](TimeTravelZF/InaccessibleGame.lean) implements draws,
descents and trips for any number of boundaries, including zero.
[InaccessibleTicks](TimeTravelZF/InaccessibleTicks.lean) proves that a
birth number uniquely identifies its page within a play. Even after trips,
a full-credit ordinary dot has its original index and prefix history.
[InaccessibleReturn](TimeTravelZF/InaccessibleReturn.lean) uses this
to prove Lemma 2.1 for every reachable marked pair. The second individual
can serve as the marker. The restored page contains the full-credit pivot,
and the proof checks the credit bounds and all parameter matches.

Even at zero boundaries the new game starts empty and records marks
within each draw. [ZeroHistory](TimeTravelZF/ZeroHistory.lean) translates
each legal old history at budget N into a legal new history at N+1.
An initial draw supplies the two roofs. A refill becomes a descent
followed by a draw. All other moves take one step each.
[ZeroCompanion](TimeTravelZF/ZeroCompanion.lean) proves that every
old companion pair in this simulation has a physical mark. On a trip
the two individuals must come from the same side because the companion's
history contains the key. [ZeroTrip](TimeTravelZF/ZeroTrip.lean)
obtains equality of birth ticks from the old archive invariant.

[ZeroStream](TimeTravelZF/ZeroStream.lean) proves that a legal prefix
of length i suffices for the first i moves of the translated schedule.
The Lean theorem `stopTransfer` concerns individual streams.
[ZeroSchedule](TimeTravelZF/ZeroSchedule.lean) gives a primitive recursive
translator on programs. Given the translated budget N+1, a parameter
and an index i, it replays i+1 source moves at N and reads position i
from the accumulated output. The theorem `singlePrefix` requires only
the success of the numerical source history of the requested length.
It proves success for the corresponding numerical output history in Lean.
[BoundaryBase](TimeTravelZF/BoundaryBase.lean) gives the internal PRA
deduction for every fixed source program in `Base.stopTransfer`.

[InaccessibleDecode](TimeTravelZF/InaccessibleDecode.lean) verifies
canonical codes for batches and histories. [InaccessibleReplay](TimeTravelZF/InaccessibleReplay.lean)
reduces the primitive recursive legality checker to initialization and
one move, with a proof that applies even to malformed histories.
For every fixed n, [InaccessibleTrip](TimeTravelZF/InaccessibleTrip.lean)
proves `Machine.legalityOK` for the complete primitive recursive program
on all budgets and history codes. [InaccessibleDraw](TimeTravelZF/InaccessibleDraw.lean)
checks the debit once and folds over the batch in birth order. Each birth
archives the current page. The trip checks the particular marked pair,
the marker, its page, the pivot, the image, the credits and the birth
ticks. [InaccessiblePaste](TimeTravelZF/InaccessiblePaste.lean)
then constructs the combined board, fixing the permanent slots. Only
the bridge sources are restricted by the target level.

[InaccessibleStopping](TimeTravelZF/InaccessibleStopping.lean) interprets
the stopping formula for each schedule. Its `transferStop` gives semantic
transfer to the old game at zero boundaries. Independently,
[InaccessibleInduction](TimeTravelZF/InaccessibleInduction.lean) identifies
each arithmetic induction instance with maximality for the corresponding
definable family of legal histories under proper extension. These results
verify the interpretations of the two schemes.

For zero boundaries, [BoundaryBoards](TimeTravelZF/BoundaryBoards.lean)
reduces the simulation in PRA to four local checks on a relation between
the encoded states. They cover the initial two roofs, an ordinary draw,
descent followed by a draw at one remaining credit, and time travel.
[BoundarySimulation](TimeTravelZF/BoundarySimulation.lean) lifts a local
simulation to an arbitrary number of source moves by quantifier-free
induction. [BoundaryAlignment](TimeTravelZF/BoundaryAlignment.lean) handles
target prefixes ending partway through a translated move.
[BoundaryReduction](TimeTravelZF/BoundaryReduction.lean) gives conditional
consistency and Π₁ reflection deductions.

[BoundaryInitial](TimeTravelZF/BoundaryInitial.lean) proves the source
seed equation. [BoundaryPlanProof](TimeTravelZF/BoundaryPlanProof.lean)
proves that the opening target draw succeeds at budget N+1 and returns
the state obtained by saving two pages and closing the two roof boards.
For any board whose dots all have level zero,
[BoundaryAutomatic](TimeTravelZF/BoundaryAutomatic.lean) proves that
automatic edges are empty and every index belongs to the roof region.
[BoundaryRoofGraph](TimeTravelZF/BoundaryRoofGraph.lean) identifies the
graph after a roof birth with the source update for the same input graph
and equal dot counts. [BoundaryOpeningGraph](TimeTravelZF/BoundaryOpeningGraph.lean)
computes the two opening pages, credits, histories and mark.
[BoundarySaturation](TimeTravelZF/BoundarySaturation.lean) evaluates the
actual saturation program at widths one and two inside PRA.

[BoundaryViewCheck](TimeTravelZF/BoundaryViewCheck.lean) compares the
current board and every saved page after adding level zero and one credit
to each source dot and omitting the target marks. PRA proves the initial
comparison and [BoundaryViewStep](TimeTravelZF/BoundaryViewStep.lean)
proves preservation by a roof birth.
[BoundaryCeilings](TimeTravelZF/BoundaryCeilings.lean) shows that insertion
inherits exactly the same ordered list of ceilings in both games.
[BoundaryBatchProof](TimeTravelZF/BoundaryBatchProof.lean) uses quantifier-free
induction to verify the entire insertion sequence followed by the roofs.
[BoundaryDrawProof](TimeTravelZF/BoundaryDrawProof.lean) gives both draw
cases for the shared fields, including the intermediate descent. The
proof works for a stronger relation given proofs of preservation by
individual births and payment.

[BoundaryTicks](TimeTravelZF/BoundaryTicks.lean) uses the archive proofs
to identify the pivot and key birth ticks and preserve that invariant.
[BoundaryTripRead](TimeTravelZF/BoundaryTripRead.lean) recovers all seven
successful source lookups and the guards from an accepted travel move.
[BoundaryTravelExecution](TimeTravelZF/BoundaryTravelExecution.lean)
then executes the target move given the companion mark and returns
the actual target paste program. [BoundaryTripProof](TimeTravelZF/BoundaryTripProof.lean)
links this calculation to the replay theorem.
[BoundaryCarry](TimeTravelZF/BoundaryCarry.lean) uses positive key credit to
compare the two caps. [BoundaryPasteEdges](TimeTravelZF/BoundaryPasteEdges.lean)
identifies the graph inputs, including the bridges into the copied region.
[BoundaryPasteDots](TimeTravelZF/BoundaryPasteDots.lean) computes the copied
list, marks and controls before closure. Positive boundary counts and the
full reflection generator remain open.

## ZF reflection under primitive recursive stopping

[TuplePiOne](TimeTravelZF/TuplePiOne.lean) binds an arbitrary finite list
of number parameters in PRA. Given a counterexample, the construction
generates the left branch of a cut on the translated sentence.
[CounterTuple](TimeTravelZF/CounterTuple.lean) reduces the certificate to
an exact return from this branch. The original proof waits on the stack
and supplies the right branch. [CounterLength](TimeTravelZF/CounterLength.lean)
proves the combined length bound and pads the run only after the stack
has become empty. [CounterSegment](TimeTravelZF/CounterSegment.lean)
gives the quantifier-free return assertion and its cut and clash rules.

[CounterTarget](TimeTravelZF/CounterTarget.lean) evaluates the translation
program inside PRA for a fixed formula with arbitrary parameter terms.
[CounterMatrix](TimeTravelZF/CounterMatrix.lean) now opens the least
inductive set and each numeral binder. Each opening uses two instructions.
How does an arbitrary counterexample become a member of the inductive
set? Write E(i) for the existence of a member satisfying the numeral
predicate for i. [CounterInductive](TimeTravelZF/CounterInductive.lean)
gives a sixteen-step contradiction from E(i), the closure clause and
the denial of E(i+1). A cut on E(i) leaves only its denial on the
recursive branch, so that branch keeps the original variable depth.
[CounterIteration](TimeTravelZF/CounterIteration.lean) proves the
resulting script correct by quantifier-free induction.
[CounterInstance](TimeTravelZF/CounterInstance.lean) uses it to
instantiate the universal formula. The deduction `AtInstance`
closes the translated matrix against the false arithmetic
instance in a specified number of steps.

[CounterEnvironment](TimeTravelZF/CounterEnvironment.lean) supplies
the original parameters and the counterexample in arithmetic input order.
[CounterRecipe](TimeTravelZF/CounterRecipe.lean) compiles deductions that
use a variable numeral predicate as an abbreviation for a pure formula.
[CounterImport](TimeTravelZF/CounterImport.lean) imports any fixed checked
ZF script into that construction. [CounterDiagonal](TimeTravelZF/CounterDiagonal.lean)
tests the full deduction for the matrix `xᵢ ≠ xᵢ`, with any allowed input
slot and parameter count.

[CounterBoolean](TimeTravelZF/CounterBoolean.lean) combines signed tests
by negation and conjunction. A failed conjunction uses the test on its
first operand to choose both the script and its exact length.
[CounterCompare](TimeTravelZF/CounterCompare.lean) reduces translated
variable comparisons to direct equality and membership tests.
To prove uniqueness for a numeral, suppose two distinct sets represent it.
[CounterConflict](TimeTravelZF/CounterConflict.lean) closes this case
for zero and reduces it for a successor to the same assertion for its
predecessor. [CounterNaturality](TimeTravelZF/CounterNaturality.lean)
proves substitution commutes with compilation of both code and cost.
[CounterUniqueness](TimeTravelZF/CounterUniqueness.lean) iterates these
scripts by quantifier-free induction in PRA. The induction tracks the
context after each cut and the exact length of the remaining script.
[CounterDisequality](TimeTravelZF/CounterDisequality.lean) proves
reflection for the universal closure over the counterexample variable
of `xᵤ ≠ xᵥ`, where either slot can also be a number parameter.

For unequal numbers, how can a script distinguish their representatives?
[CounterStrictIteration](TimeTravelZF/CounterStrictIteration.lean)
shows that a representative of x belongs to every representative of
x + i + 1. The proof uses quantifier-free induction on i, starting with
uniqueness at x. [CounterCycle](TimeTravelZF/CounterCycle.lean) applies
Pairing and Regularity to exclude a two-cycle, including a self-loop.
This rules out both equality and reverse membership.
[CounterBranches](TimeTravelZF/CounterBranches.lean) selects the required
script and length for each outcome. [CounterOrder](TimeTravelZF/CounterOrder.lean)
derives `reflectOrder` under primitive recursive stopping whenever the
matrix is a Boolean combination of equality and order comparisons of
variables.

[CounterChoose](TimeTravelZF/CounterChoose.lean) introduces any finite
list of numeral witnesses while retaining the least inductive set and
the original hypotheses. [CounterSuccessorMeaning](TimeTravelZF/CounterSuccessorMeaning.lean)
compiles both implications between a term's value formula and the numeral
predicate at its arithmetic value for terms built from variables, zero
and successor. Both scripts apply to arbitrary candidate outputs.
[CounterTermCheck](TimeTravelZF/CounterTermCheck.lean) connects these
scripts to reflection. For a true comparison the proof constructs both
witnesses. For a false comparison it opens the two witnesses offered by
the translated formula. The theorem `reflectSuccessor` permits arbitrary
Boolean combinations of such comparisons under a universal number
quantifier. The same comparison proof accepts further term constructors
once their two evaluation scripts are supplied.

How can a proof read a finite graph backward without constructing a
new set at every step? [CounterTrace](TimeTravelZF/CounterTrace.lean)
keeps functionality, the initial and final entries and the transition
rule. It drops the requirement that every graph member have an index
in the shortened domain. [CounterTraceZero](TimeTravelZF/CounterTraceZero.lean)
recovers the initial value at zero. [CounterTraceDescent](TimeTravelZF/CounterTraceDescent.lean)
uses the same graph to recover the predecessor value and the final
transition for both addition and multiplication. These are fixed ZF
deductions. [CounterDecode](TimeTravelZF/CounterDecode.lean) recovers
both coordinates of Kuratowski pairs, including the case of coincident
coordinates. [CounterTraceSeed](TimeTravelZF/CounterTraceSeed.lean)
constructs the exact graph at zero in ZF by taking the singleton of the
initial ordered pair. [CounterExactStep](TimeTravelZF/CounterExactStep.lean)
extends an exact graph by adjoining the ordered pair of the next index
and the new output. Every old entry has an index belonging to the new
index, so a collision would give a self-membership. Regularity rules
this out. The proof checks all old transitions and the final transition.
[CounterReindex](TimeTravelZF/CounterReindex.lean) transports all eleven
rules to new slots. Numeral labels are independent of the object slots
shifted by a binder. [CounterAddition](TimeTravelZF/CounterAddition.lean)
and [CounterMultiplication](TimeTravelZF/CounterMultiplication.lean) use
the graph deductions to close the base and step cases for two failures.
One failure offers a trace with a wrong output. The other offers the
correct output and denies that an exact trace exists. The multiplication
step also uses addition at the old product and the left operand. Its
forward proof needs a witness for that old product.

[CounterBinaryIteration](TimeTravelZF/CounterBinaryIteration.lean) proves
a common quantifier-free induction in PRA. Counting back from the final
index reconstructs the pending cuts at each recursive call.
[CounterSumRun](TimeTravelZF/CounterSumRun.lean) supplies the programs
and lengths for both addition deductions at arbitrary numeral inputs.
[CounterProductWitness](TimeTravelZF/CounterProductWitness.lean) opens
Infinity and applies numeral existence inside the resulting inductive set.
[CounterProductStep](TimeTravelZF/CounterProductStep.lean) uses this
witness and the addition script at the old product.
[CounterProductRun](TimeTravelZF/CounterProductRun.lean) closes the
same induction for multiplication. Binary.refute now handles all four
closed failures.

How does the proof apply when an operand is itself a sum or product?
[CounterCompositeRules](TimeTravelZF/CounterCompositeRules.lean) moves
the operand proofs under the output binder. In the forward direction
it reads the two operands of the offered graph. In the reverse direction
it supplies numeral witnesses for both operands and constructs the graph.
[CounterPolynomial](TimeTravelZF/CounterPolynomial.lean) applies the rules
by recursion on terms. For arbitrary number parameters, `reflectPolynomial`
derives reflection under primitive recursive stopping for a single
universal number quantifier over any Boolean combination of polynomial
equalities and strict inequalities.

A false bounded existential presents a candidate below a numerical bound.
[CounterBoundDescent](TimeTravelZF/CounterBoundDescent.lean) keeps the
candidate in slot zero and reduces a successor bound to two cases.
The candidate either represents the predecessor or lies below it.
[CounterBoundIteration](TimeTravelZF/CounterBoundIteration.lean)
checks the recursive script and its length by quantifier-free induction,
given a child script for the first case and a preserved quantifier-free
side condition.

[CounterSearchProof](TimeTravelZF/CounterSearchProof.lean) stores a
successful index plus one. The value zero therefore means that the search
failed, even when index zero is a possible witness. Keeping an arbitrary
candidate free gives both directions by quantifier-free induction.
[SpecializeProof](TimeTravelZF/SpecializeProof.lean) implements simultaneous
substitution through every rule of the PRA calculus, including induction.
[CounterSearchDecision](TimeTravelZF/CounterSearchDecision.lean) uses
this to derive a decision for a bounded existential from a decision for
its body.

[CounterBoundChild](TimeTravelZF/CounterBoundChild.lean) applies the
negative body script directly at the fresh arithmetic variable of the
induction step. The quantifier-free condition records the parameters,
the least inductive set, the body at the candidate, the slot bound and
the failed search. The scan now handles the negative case given the
candidate's membership in a numeral for the bound.

[CounterGuardRead](TimeTravelZF/CounterGuardRead.lean) derives that
membership from the comparison by identifying the left witness with
the candidate and evaluating the right witness at the original parameters.
For a successful search, [CounterGuardPositive](TimeTravelZF/CounterGuardPositive.lean)
opens the chosen numeral and uses its membership in the least inductive set.
[CounterGuardCompile](TimeTravelZF/CounterGuardCompile.lean) combines
both scripts recursively. The theorem `reflectBounded` allows one
universal number quantifier over any matrix generated by polynomial
comparisons, negation, conjunction and bounded existential quantification.
The bound may depend on earlier variables.

[CounterPrefixRun](TimeTravelZF/CounterPrefixRun.lean) opens any finite
number of universal quantifiers in order. The original parameter tuple
remains fixed while the list of witnesses grows. At the matrix the newest
witness occupies slot zero. [CounterPrefixProof](TimeTravelZF/CounterPrefixProof.lean)
discharges those witnesses inside PRA. The result `reflectPiOne` accepts
any finite universal prefix over the same bounded matrices, including
the empty prefix.

## Development history

The notes below describe intermediate constructions. Earlier open obligations
for the ZF replay are superseded by the proof above.

When a conjunction is split, its children can become active. The
[recursive arithmetic check](TimeTravelZF/TripAgreementProofTreeDepthDeep.lean)
therefore checks each child at its own frame. A
[paired induction](TimeTravelZF/TripAgreementProofTreeDepthDeepInduction.lean)
transfers this check between valid trees with compatible formulas,
equal closed numerical codes and matching evidence. This covers
[copying and changes of frame](TimeTravelZF/TripAgreementProofTreeDepthDeepContext.lean).
It requires the source check and validity of both trees.
The [archive](TimeTravelZF/TripAgreementProofTreeDepthDeepArchive.lean)
pairs each log position with its saved trees. On return, the argument
and the restored context together satisfy the recursive check.
[Opening a binder](TimeTravelZF/TripAgreementProofTreeDepthDeepMapped.lean)
also rebuilds the surrounding proofs. The check follows each one
using equality of its closed numerical code.
The [arithmetic returns](TimeTravelZF/TripAgreementProofTreeDepthDeepGap.lean)
include proofs of the equality below the witness binder. The
[conditional legality lemma](TimeTravelZF/TripAgreementProofTreeDepthDeepLegal.lean)
uses the recursive check to rule out a false nonzero instruction.
It still assumes the earlier scanner case, the diagonal property
and the deferred cases.

For the [downward row move](TimeTravelZF/TripAgreementProofTreeDepthDeepBound.lean),
the recursive check on the newly constructed argument is equivalent
in PRA to a strict inequality. The level read from the membership
evidence must be below the value of the supplied number term.
The check of the first conjunct forces this inequality even before
the return. Proving it for every reachable row read remains open.

The [membership test](TimeTravelZF/TripAgreementProofTreeDepthLedgerEdge.lean)
uses the target point's roof flag and the label at its birth time.
A [row or bank read](TimeTravelZF/TripAgreementProofTreeDepthLedgerRead.lean)
recovers the list tag, and a row read also recovers the strict bound,
given the membership test and a matching labelled point.
[Transport](TimeTravelZF/TripAgreementProofTreeDepthLedgerMove.lean)
covers old points, copied points and restored points. The global
proof must still supply the labels and membership test at every use.
The [birth calculation](TimeTravelZF/TripAgreementProofTreeDepthLedgerNew.lean)
locates the new bank and [every supplied row](TimeTravelZF/TripAgreementProofTreeDepthLedgerAll.lean).
For an initial board with width m and clock t, row i appears at
position m + i with label i at time t + i. Later births preserve
the position and its label.
A [row chain](TimeTravelZF/TripAgreementProofTreeDepthLedgerChain.lean)
records consecutive coordinates in descending order. Its top coordinate
minus its level recovers the start of the block. Selecting a smaller
level returns a shorter checked chain, and copying commutes with this
selection. The proof uses a bounded scan over the labels.
The [membership proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerMember.lean)
also carries the chain of the subject when the target permits row
reads. [Reading it back](TimeTravelZF/TripAgreementProofTreeDepthLedgerCycle.lean)
recovers the exact suffix and level, including after transport of the
subject and target. This is a local rule for certified inputs.
The [row rules](TimeTravelZF/TripAgreementProofTreeDepthLedgerRules.lean)
read the strict premise of row selection from the arithmetic context.
The [binder calculations](TimeTravelZF/TripAgreementProofTreeDepthLedgerBind.lean)
identify the new subject at position zero and the old target at its
shifted position.

A point's birth time and roof flag must agree across equality edges.
[Inverting the grid filter](TimeTravelZF/TripAgreementProofTreeDepthColorGrid.lean)
recovers both bounds and the test on a selected pair.
[Induction on the closure stages](TimeTravelZF/TripAgreementProofTreeDepthColorClosure.lean)
then preserves agreement. The input edges still require a separate
argument for each board operation.
[Draws and trips](TimeTravelZF/TripAgreementProofTreeDepthColorTrip.lean)
now preserve graph coherence provided the restored graph is coherent,
the two histories agree on their common slots and each mark history
entry matches the corresponding restored point. The
[board invariant](TimeTravelZF/TripAgreementProofTreeDepthColorBoards.lean)
checks each actual history position against the board at its point's
birth time. The trip guards then force the pivot and key to share a
birth time. [Trips](TimeTravelZF/TripAgreementProofTreeDepthColorStep.lean)
and [draws](TimeTravelZF/TripAgreementProofTreeDepthColorRun.lean)
preserve the check on all boards, including saved pages.
The [seed proof](TimeTravelZF/TripAgreementProofTreeDepthColorStart.lean)
checks the explicit two points and both saved pages. A separate
[finite scan](TimeTravelZF/TripAgreementProofTreeDepthColorChecked.lean)
records graph reflexivity. The conditional one-step legality proof
now obtains reflexivity from this state check.

On [return](TimeTravelZF/TripAgreementProofTreeDepthLedgerRoute.lean),
each used receiver slot is related to the shifted argument slot.
The mask check supplies the slot bound. Reflexivity at the argument
then lets the saved history and the current comparison meet there.
The [atomic calculation](TimeTravelZF/TripAgreementProofTreeDepthLedgerReceive.lean)
transfers membership, roof, bank and row facts. The row level is
read from the closed numerical code. These are the leaves of a
[recursive test](TimeTravelZF/TripAgreementProofTreeDepthLedgerTree.lean).
[Path induction](TimeTravelZF/TripAgreementProofTreePathLedgerInduction.lean)
handles the entire tree, including both kinds of binders. The labels
appear only in the induction test. The [application theorem](TimeTravelZF/TripAgreementProofTreePathLedgerApply.lean)
proves that the existing application program returns a valid tree
with the recursive inspection, arithmetic and ledger checks. It uses
valid receiver and argument trees in one frame, the three argument
checks and the current board invariant. The ticket gives the next
board invariant.
[Moving a context](TimeTravelZF/TripAgreementProofTreeDepthLedgerStayStep.lean)
allows its point list and label list to grow. The source board's
history check bounds each used birth time by the old label count.
On [return](TimeTravelZF/TripAgreementProofTreeDepthLedgerTreeReturn.lean)
the ticket identifies the saved page, so this bound also applies
to its context when the ledger check there is available.

A log row alone need not identify a page of the physical archive.
The [saved ledger test](TimeTravelZF/TripAgreementProofTreeDepthLedgerSaved.lean)
therefore requires membership of its page in that archive.
When labels grow, the [preservation proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerSavedMove.lean)
reads both log tests at the same index and uses the old page bounds.
[Cut](TimeTravelZF/TripAgreementProofTreeDepthLedgerCut.lean) supplies
membership from the draw reservation. [Invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerInvoke.lean)
retrieves the saved context from the checked log.
For downward row movement, the [checked membership and row](TimeTravelZF/TripAgreementProofTreeDepthLedgerDown.lean)
supply the strict inequality needed to validate the new tree. The
[bank and common element rules](TimeTravelZF/TripAgreementProofTreeDepthLedgerGiftReturn.lean)
also return checked evidence.
The [combined transition proofs](TimeTravelZF/TripAgreementProofTreeDepthLedgerDispatch.lean)
pass all three checks to the ordinary and special return branches for
clash, drawing, row and arithmetic instructions. Cut and restriction
pass them directly to the next configuration. The remaining cases
and the induction over the complete run are open.
[Conjunction formation and unpacking](TimeTravelZF/TripAgreementProofTreeDepthLedgerPairs.lean)
preserve the checks by induction over each proof whose frame changes.
An equality records two live points with the same flag and birth time.
This prevents [substitution](TimeTravelZF/TripAgreementProofTreeDepthLedgerGraph.lean)
from carrying a roof membership into a bank. The graph rules now
preserve this condition, including after copying.
A [single induction on the source formula](TimeTravelZF/TripAgreementProofTreeDepthLedgerSubstitution.lean)
handles object renaming and numerical substitution. The resulting
[dispatch theorem](TimeTravelZF/TripAgreementProofTreeDepthLedgerLogical.lean)
covers the logical instructions together with graph, drawing and
arithmetic cases. Its hypotheses still include the source scanner,
four deferred families, and the continuation proofs.
The [initial configuration](TimeTravelZF/TripAgreementProofTreeDepthLedgerInvariant.lean)
follows from the checked ZF refutation. Both the ordinary state and
the special return have [quantifier-free formulas](TimeTravelZF/TripAgreementProofTreeDepthLedgerFree.lean).
The induction still needs a primitive recursive choice of successive
certificates and proofs of all remaining transitions.
For least numbers, [the reply proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerMinimumResponse.lean)
extracts a strictly smaller witness and identifies the precise saved
denial read by the machine. The proof still needs a certificate for
the entire archived context at that denial. For each stack index,
[the access proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerMinimumAccess.lean)
derives the required credit from the goal's credit bound and identifies
the two live roof points, saved page and newly appended log row.
The global source of the goal's credit bound remains open.
For each index through the final draw, Minimum.checkedAt now constructs
a denial leaf with the exact saved frame, object rows and log reference.
It proves all four checks for that leaf given the goal budget, live rows
and scope bound.
Minimum.saveEarlier writes the old bound as a numeral in the comparison.
Minimum.recoverEarlier checks the original denial again in its own number
environment. Both work with an arbitrary archived source, preserving the
payload and the packet fields.
Minimum.startRows and Minimum.growOnDraw give the base and successor
for the whole list of checked proof leaves. The successor uses the real
log append and changes every owner by a primitive recursive map.
Minimum.answerFromStack and Minimum.offerFromStack obtain the selected
denial by index.

Minimum.Build.finish verifies the primitive recursion for log, annotations,
references, current proof trees and packets and the two parallel archives.
It proves Context.checks, Context.linked and Store.valid by quantifier-free
PRA induction. Each saved list uses its own page with the final archive.
Minimum.Build.lastDenial retrieves the last checked denial from that run.
The hypotheses include the budget and object bounds, live rows, the old
archive check and a usable goal denial. Minimum.Build.build now preserves
the page archive and all ledger checks. Minimum.Build.original retains
the old context in the extended archive. With the positive premise,
Minimum.Build.emitMinimum computes instruction 26 through afterCode's
input and checks the resulting invocation.

Ledger.minimumCases reduces the deferred cases to insertion, collection
and regularity for a gate accepting the minimum rows at reachable sites.
The funded wrapper tests the pivot credit against the original formula's
grade. Ledger.payment recovers the required bound for a selected denial
even when the current formula differs from the stored one. The rule
checks the draw and trip and supplies the ordinary or special continuation
with the resulting store and ledger.

Ledger.dispatchWithMinimum supplies the minimum gate by collecting the
least formulas in the thirteen library trees. Each test reads the saved
formula, frame and context. Ledger.splitMinimum recovers a matching
minimum row or passes the return to the remaining gate.
Ledger.dispatchSpecialMinimum checks the matching reply after transport.
It reads the receiver at slot zero and the denial at i+1 using the
strict inequality i < j from the received proof. The return uses no
extra draw. Both dispatch results assume their successor continuations.
The fallback gate, remaining cases and global iteration are open.

TriggerDraw.insertReturn and collectReturn compute the physical draw
blocks and return to the selected receiver for instructions 18 and 19.
Insertion assumes a bounded precedence edge to a roof. TriggerDraw.insertion
and collection extend the ledger checks on the original context, with
the insertion label recorded at the first draw. Destination preservation
also requires admission by the fallback gate. Deriving the physical edge
and checking the new argument trees remain open.

Ledger.Floyd.all proves the intermediate-vertex invariant for
Diagram.closeEdges by quantifier-free induction over the actual stages.
Three bounded loops test the vertices. Floyd.drawClosed and tripClosed
give transitivity of the two physical relations after any positive draw
and any paste. Floyd.physical also checks equality symmetry and
substitution of equal endpoints into precedence edges. Search.extract
recovers the original edge witnessing a successful arrow test.
Floyd.reattach changes its endpoints, and Action.close preserves this
operation at every closure stage. The seed, births, positive draws and
pastes satisfy the combined check.

[Physical facts at an occurrence](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalTransfer.lean)
require actual equality for tag zero and actual precedence for membership
and order. These facts survive a draw, either side of a paste, a change of
environment and a nested return. An order occurrence and a ceiling then
supply the insertion premise.

The [recursive physical check](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalTree.lean)
visits both children of a conjunction and the body of each existential.
[Context lookup](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalLookup.lean)
reads the checked occurrence in the active frame. All seven
[graph rules](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalGraph.lean)
produce checked argument trees given the relevant board and context
invariants. In particular, cover uses its precedence premise for the
physical edge.

[Path induction](TimeTravelZF/TripAgreementProofTreePathPhysicalInduction.lean)
transfers the recursive physical check to the rebuilt argument. The
[archive proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalViews.lean)
handles the page at the intermediate birth and its unchanged coordinates
after a paste. [Invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalReturn.lean)
combines the rebuilt argument with the saved trees.

The [physical state](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalState.lean)
checks the current board, the active trees and the trees at each saved
log position. Invocation retrieves its saved check using the selected
receiver's index. A cut appends the current trees checked at the
intermediate page. The [insertion and collection draw sequences](TimeTravelZF/TripAgreementProofTreeDepthLedgerPhysicalTriggers.lean)
append empty contexts for the new triggers and preserve earlier entries.
The [insertion proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerBetween.lean)
unfolds both insertion steps. The second point lies above the base by
transitivity and below the original ceiling by the birth rule. Both
edges survive the roof draws and the two subsequent triggers.
The [argument trees](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetTrees.lean)
use that second point and the collection point at offset five.
[Invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetInvoke.lean)
checks the resulting return at the actual log and packet positions,
given the three saved callers.

Why does clearing the saved number environment leave these callers valid?
[Induction on source formula codes](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetNumbers.lean)
shows that numerical closure of a scoped embedded formula is independent
of the number environment. The two insertion formulas and the collection
formula inherit this property. Their [object bindings](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetScope.lean)
match those of the extended frame. The [checked returns](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetAdmission.lean)
therefore derive all three caller checks from the source scope, funding,
context and state premises.

The [log check](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetFilter.lean)
tests the saved frame before demanding evidence for a set trigger.
The minimum frame fails this test because its numerical stack is nonempty.
[Insertion and collection](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetDispatch.lean)
issue the checked entries and hand the updated state to either successor.
The [special return](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetSplit.lean)
retains the log position and recovers the selected source, credit, page
and bindings for the applicable tag. The dispatch proofs assume the
successor continuations.

[Reading the returned proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerSetRespond.lean)
recovers the witness, the individual positive proofs and the negative
continuation from the same occurrence. Each subtree retains the recursive
checks at the extended owner frame. The insertion membership rule still
needs evidence for reopening the saved proof. Constructing the responses
and preserving the combined invariant throughout the compiler remain open.

[Mark histories](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealImages.lean)
record the images of the member and pivot at the second roof. Both
images survive copying and physical substitution. [Opening the member](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealOpen.lean)
uses its lower edge on the frozen page. The pivot need not have a
lower edge to itself. These lemmas still require an authenticated
history, the appropriate parameter rows and the comparison of the
projected formulas.

[The two-roof write](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealWrite.lean)
pads the record list up to the second roof and writes the payload at its
actual tick. [Copying](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTravel.lean)
shifts the roof addresses and preserves the indexed payload.
[The recursive check](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRules.lean)
rejects every evidence tag except 5 for a membership leaf whose target
has the insertion label and flag zero. This check authenticates the
reference. The validity of the proof stored in each record and preservation
of the new check throughout replay remain separate obligations.

[Preservation on a growing board](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealStay.lean)
is a PRA induction over all smaller proof codes. It uses preservation of
point slots and physical equalities, extension of the label and record lists,
and a nondecreasing cutoff. [Return and comparison](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealReceive.lean)
handle the individual membership test on the pasted board.

[Recursive return](TimeTravelZF/TripAgreementProofTreePathSealInduction.lean)
carries the original label test alongside the seal test on every input
subtree. [Application](TimeTravelZF/TripAgreementProofTreePathSealApply.lean)
uses the same binary copy program as the machine.
[Invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealInvoke.lean)
then checks the new head and the resumed context together, given the
saved row checks.

[The archive check](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealSavedMove.lean)
pairs each saved log occurrence with its own proof trees. The check
survives [cuts and invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealCut.lean)
and [insertion and collection draws](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTriggers.lean).
[Issuing a seal](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealIssue.lean)
extends the same record list for the new reference and all older contexts.
[Saving a proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBodyBirth.lean)
places it on the actual page before the second roof. The proof's cutoff
is the new record's index. [The write](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRecordIssue.lean)
checks both the earlier entries and the new entry, storing the page,
frame, formula and proof tree. [Lookup and reopening](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRecordOpen.lean)
recover the checked proof for the stored formula with a strictly smaller
cutoff.

[The binding check](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealMatchIssue.lean)
requires the full pivot, its lower edge, the insertion label and the
argument's exact frame at issuance. [Projection](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealProject.lean)
uses the insertion renaming twice. The skipped pivot slots can differ.
[The reply](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealMatchReply.lean)
matches the saved formula and ordered parameters to the receiver via
the stamp of the copied pivot. [Trip legality](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealMatchTrip.lean)
uses the current paying pair and the separate saved pair. These results
assume the checked records and selected membership.

[History lengths](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealWidth.lean)
match the widths of the pages named by the dots' stamps, including dots
on frozen pages. [Drawing and copying](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealWidthStep.lean)
preserve this check. [The seed and left reply](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealWidthEnd.lean)
establish it initially and use it to identify the machine's actual shift
with the saved page width.

[Transport of a denial](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPaid.lean)
uses the credit of the paying dot independently of the saved pair.
[The left branch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPaidLeft.lean)
supplies this credit and bounds the rank of the denied matrix. Given
the incoming entry, it produces the transported entry at the machine's
shift. [The caller](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanCaller.lean)
comes from the denial in the actual returned proof tree.
[The compiler](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanRoute.lean)
selects the left plan on tag 3. [Its execution](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanRun.lean)
makes both trips and supplies the stored argument to the denial, yielding
the next synchronized machine state.

[Membership recovery](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanMember.lean)
reads the witness and representative at slots zero and one of the returned
tree. The label of the paying dot forces the seal check at that leaf.
[The combined step](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanStep.lean)
derives the check and preserves the page records, widths and clocks through
both trips. It assumes the seal checks for the returned context and the
archive invariant. [Draw and issue](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanAdvance.lean)
preserve the latter under the stated formation checks.

[Comparison through a common environment](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanCompose.lean)
uses transitivity of the graph on the destination of the first trip.
It lets the denial accept the recorded argument in its own object
environment. [Rebuilding the argument](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanReceive.lean)
uses the recorded cutoff before extending the seal check to the current
tape length. [The checked step](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanChecked.lean)
returns the synchronized state, the page checks and the rebuilt head proof
for the same destination.

[Restoring the tail](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanTail.lean)
uses the denial's own archive reference after the first trip.
[Rejoining the context](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanRejoin.lean)
adds the rebuilt argument and restores the checks for every saved dependency.
[Left insertion continuation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanContinue.lean)
now hands the combined invariant to either the ordinary or special
continuation. It requires a checked return selected by the set handler
with tag 3. [The active invariant](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanActive.lean)
holds initially and is preserved by restriction, positive draws and the
keep instruction.

[Cut](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanCut.lean)
extends the saved tables and records the newly introduced denial.
[Invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanApply.lean)
passes the active checks to both continuation cases, including a clash.
[Unpacking](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanUnpack.lean)
selects both subtrees. [Building a pair](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanSplit.lean)
uses a shared PRA induction to show that changing the frame preserves
the physical and seal checks on each input.

[Logical dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanLogical.lean)
now carries both checks through object and number witnesses and instances.
The two structural substitutions preserve the actual endpoints of physical
edges and the reference to each saved membership proof. This covers the
logical cases subject to continuations for the legacy scanner and axiom
instructions.

[Graph instructions](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanGraphCases.lean)
now check both endpoints when equality changes a membership argument.
The cover rule uses the physical order premise and the roof flag.
[Arithmetic instructions](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanCalcCases.lean)
preserve the same checks for calculation, row equality, predecessor and
gap witnesses.

[Draw cases](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanRoof.lean)
include the two physical edges to the common roof, including a default
lookup at zero. [Row descent](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanDown.lean)
and bank membership recover numerical witnesses. Bank supply and row
ascent require physical order evidence connecting the stored trace
to its current endpoint.

[Trace order](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTraceOrder.lean)
checks consecutive edges and physical equality at the actual endpoint.
Quantifier-free induction connects each earlier point to that endpoint.
[Row ascent](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanAscent.lean)
now returns the checked argument given this trace condition.

[Bank issuance](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealIssueRun.lean)
uses quantifier-free induction on the number of insertions to prove the
consecutive edges and the final point's edge to the upper roof.
[Bank creation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealIssueBank.lean)
links that roof to the initial bank. [Supply](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanSupply.lean)
requires this link at the selected occurrence. The link and both forms
of [row payload](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTracePayload.lean)
survive shifted copying.

[Occurrence checks](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealGeometryLookup.lean)
recover bank, row and conditional membership evidence from the exact
selected tree, including when its stored frame differs from the caller's.
The [catalogue dispatcher](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealPlanCatalog.lean)
uses an aligned context of these checks for both supply and ascent.
[Transfer to a receiver](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealGeometryReceive.lean)
is verified at individual nodes. [Recursive copying](TimeTravelZF/TripAgreementProofTreePathGeometryApply.lean)
uses the original path program and carries the atomic safety and ledger
checks at each child. [Invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealGeometryInvoke.lean)
combines the copied argument with the restored context given its saved
evidence. [Archive updates](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealGeometryCut.lean)
now preserve the paired log and tree checks through cuts and calls.
[Substitution](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealGeometrySlots.lean)
preserves bank edges, row traces and conditional membership checks.
The [logical dispatcher](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealFullLogical.lean)
carries both components through the logical rules, including witness
opening and instantiation for both sorts. The [combined dispatcher](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealFullGraphCases.lean)
also handles graph and arithmetic rules and the [six drawing and row cases](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealFullSix.lean).
It recovers bank edges and row traces from the active state.
[Insertion and collection](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealFullSetCases.lean)
now pass from quoted source instructions through registration and invocation
to the ordinary or special continuation. The proof derives the scope checks
from the live environment width. For [regularity](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularOffer.lean),
PRA induction verifies the variable padding block, the pinning draw and
the two-roof draw for initial and renewed offers under the stated credit
and pointer conditions. [Regularity emission and return](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularSync.lean)
now synchronize both branches with the actual machine. The
[saved pointer check](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealClear.lean)
recovers a clear pointer for ordinary continuations from their own saved
pages. The [regularity record](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularAccess.lean)
has a checked ticket and log address with both dependencies.
[Renewal](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularRestore.lean)
recovers the two controls from a matching saved key and the live pivot.
The [regularity gate](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularAdmit.lean)
checks the formula, frame, context and key on one saved row. An accepted
live row restores the pointer to its second object. The
[renewed instruction](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularRenew.lean)
uses the incoming witness, its two membership edges, and the denial
in the first dependency. The full dispatcher preserves the source
ticket's liveness for this step. [Quantifier-free induction](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularIteration.lean)
preserves the proof store and full active checks through the variable
number of padding moves and the final draws for [both branches](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularBranches.lean).
The [regularity log entry](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularSites.lean)
passes the funded destination check, preserves ordinary pointer clearance
and falls outside the set-rule filter. The [saved view](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularView.lean)
agrees with a cut at the pinned board. [Initial](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularWrite.lean)
and [renewed](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularAgain.lean)
registration now recover the denial and store both dependencies.
The [slot exchange](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularOutgoing.lean)
checks both values and presence before calling the saved denial.
The [initial witness](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularInitialWitness.lean)
combines that call with the selected membership proof. The
[initial dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularDispatch.lean)
routes it to the successor handlers. The
[renewal witness](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularRenewedWitness.lean)
uses the returned overlap at the restored frame. The
[renewal dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularResume.lean)
skips the overlap by its tag and selects the first saved denial in the
restored context. [Quoted replay](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealRegularCases.lean)
reduces the remaining quoted case to least witnesses.
The [least-witness transfer](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealLeastTransfer.lean)
preserves clearance, set checks and drawing records on the same generated
stack as the original store and ledger. [Stack induction](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealLeastInduction.lean)
checks physical edges, traces and geometry on the saved proof trees.
The [outgoing proof](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealLeastOffer.lean)
combines the numerical instance with the denial from that stack.
[Minimum.Build.quoted](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealLeastCatalog.lean)
covers every quoted instruction given the legacy scanner case and the
successor and special return handlers.
[Least-witness returns](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealLeastRespond.lean)
retain the positive proof after removing the old numerical bound and
recover the matching denial. [Special dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealLeastHandler.lean)
now treats least witnesses and regularity given successor handlers.
The remaining special rows are insertion and collection.
A [parallel tape check](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTapeTest.lean)
verifies each nonempty record's proof geometry on its saved page.
[Issuance](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTapeIssue.lean)
preserves this check and [left insertion](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealTapeLeft.lean)
uses it to copy the saved proof to its caller. Both active and return
states carry this tape check. [Set dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealFullSetReturns.lean)
handles the left case, leaving right insertion and collection. Their
[shared first trip](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackPlan.lean)
and [two](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackSeal.lean)
[replies](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackCollect.lean)
have checked program equations. [First-trip legality](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackGuards.lean)
uses the saved pivot and the diagonal at the current key.
[Playback](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackPlay.lean)
restores the page budget for the next draw. [Right invocation](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackInvoke.lean)
synchronizes the emitted action given the transported denial ticket.
[Denial transport](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackDenial.lean)
recovers the caller from the returned triple and moves it through the trip and draw.
[Right insertion](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackRight.lean)
now invokes the caller directly. Collection gets its ticket on the same board.
[The copied edge](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackEdge.lean)
uses the common history to identify the copied representative with the original one.
[The copy index](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackPermit.lean)
encodes the actual first trip without adding a log entry.
[Both positive proofs](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackPositive.lean)
are valid on the restored board with the shifted witness and original parameters.
[Copying the evidence](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackEvidence.lean)
preserves the checks for both positive witnesses on the same rebuilt trees.
[Right insertion](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackWrite.lean)
stores its witness on the birth page. The shifted representative has the same stamp,
so [membership](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackMembership.lean)
can be supplied to the original caller.
[Dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackDispatch.lean)
now handles both insertion branches given the successor handlers.
[Collection's second trip](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackCrossPlay.lean)
checks the older pivot against the fresh marker and carries the archives.
[The second denial copy](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackCrossCaller.lean)
retains the caller with both object shifts.
[The emitted collection reply](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackCrossInvoke.lean)
now reaches that caller.
[The translated matrix](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackGap.lean)
ignores its third object slot, so the first copy can already carry the future roof index.
[The existential answer](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackExistential.lean)
combines the preserved matrix with the new roof membership.
[Object comparison](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackCompare.lean)
uses the lower edge for the argument, shared history for earlier parameters,
and the transported first comparison for the roof.
[Collection dispatch](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackComplete.lean)
now closes the last set return.
[The simultaneous step](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackHandlers.lean)
takes successor continuations and the ordinary scanner case. It supplies all
quoted and special branches. Ordinary.scanStep handles four restrictions,
unpacking, clash, split and cuts given WidthScan.valid on the current subtree.
[Four further cases](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackEdges.lean)
handle membership edges, transitivity, common roofs and fresh banks. They
decode arbitrary numerical arguments and use the physical board and return
proofs shared with quoted execution.
WidthScan uses the index (x, x + (x + d)) for address x and width d. Both
coordinates decrease even when entry into a witness increases d by one.
The scan checks the formula at a cut, both children, the child of each
entering unary instruction at its own width, and the object index at an
instance. For [insertion and collection](TimeTravelZF/TripAgreementWidthPayload.lean)
it checks the original formula before renaming. The renamed trigger alone
cannot distinguish malformed code 0 from code 1. The compiler proves these
checks at the two sites where it emits the leaves.
[Replay](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackSetLeaves.lean)
uses the checks to dispatch the same argument and payload.
[Arithmetic leaves](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackStock.lean)
use the calculation stored with the matching context. Closed proofs require
no object slots. For the two saved Replacement proofs,
[following a free occurrence](TimeTravelZF/TripAgreementProofTreeDepthLedgerSavedScope.lean)
in the selected denial recovers widths seven and five. This uses the right
side of the comparison because the caller can use different slot numbers.
[Witness and instance](TimeTravelZF/TripAgreementProofTreeDepthLedgerDynamicBranches.lean)
now reduce to [two reindexing operations](TimeTravelZF/TripAgreementProofTreeDepthLedgerDynamicTransfer.lean).
The witness map preserves each packet by position, even for repeated formulas.
An instance must reconstruct a proof of the body under the extended environment.
[Retain.operations](TimeTravelZF/TripAgreementProofTreePathRetainReindex.lean)
now supplies both constructions, using one primitive recursive program for
the lifted rows and a separate tree reconstruction for the instance.

Why can an instance recover a comparison when substitution merges two slots?
[The slot check](TimeTravelZF/TripAgreementSlotBind.lean) compares each original
slot with its own image, both for its value and for its presence in the list.
Under a binder the two lists acquire the same head. The
[nested index equation](TimeTravelZF/TripAgreementSlotNested.lean) then
lets a free occurrence read the same value at any additional binder depth.
[Inverse comparison](TimeTravelZF/TripAgreementRestoreInduction.lean)
follows the original formula and its image with separate size allowances.
[The instance rule](TimeTravelZF/TripAgreementSlotFrames.lean) recovers
the comparison in the extended environment from the comparison at the
substituted formula. [Forward comparison](TimeTravelZF/TripAgreementPromoteInduction.lean)
uses the same slot check when the available comparison concerns the original
formula. Both directions allow a nonzero starting depth.
[Terminal reconstruction](TimeTravelZF/TripAgreementProofTreeRowsTerminal.lean)
preserves the caller pointer and the numerical projection for an arbitrary
encoded leaf. A denial uses the comparison on its entire formula before
opening its body. Path.Retain.rebuild traverses the certificate and preserves
its caller pointer. RebuildRows.Direction transports the renaming equation
and both environments to each child, in either direction. Path.Retain.liftValid
and restoreValid prove ordinary validity for arbitrary encoded trees by
quantifier-free path induction in PRA. Retain.AuxCheck.preserve lifts
a local check to the entire rebuilt tree. Its inspection and deep instances
preserve atomic safety and numerical truth separately. The remaining four
checks use exact equality of the board points read at the original and
renamed slots. Rows.moves lifts every context entry by its position and
preserves the pointer of that particular entry.
DiagonalRead.recover transfers the masked self-comparison to a live board by
quantifier-free induction on a single formula and its remaining allowance.
Ordinary.compileSource proves the test for rendered scoped formulas without
a board. Ordinary.checkedCut uses it at replay. The bare scanner does not
constrain the scope of an arbitrary cut. The ordinary branch of Depth.program
now checks width alongside the scanner, including on saved left subtrees.
[Root initialization](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackRoot.lean)
requires three [compiler premises](TimeTravelZF/TripAgreementWidthFamily.lean)
for substitution, Separation and Replacement. The logical rows, fixed books
and iterated closures are proved. Capped.closeBinder moves the first object
slot under an existential binder using induction restricted to the remaining
allowance. At a positive index the renaming tail receives its predecessor,
saving one slot per removed head. The [matrix induction](TimeTravelZF/TripAgreementWidthDescent.lean)
checks the width of generated comparison proofs. Both shifted coordinates
stay in range under a binder. The [atomic case](TimeTravelZF/TripAgreementWidthOrient.lean)
handles reflexivity, symmetry and congruence for arbitrary in-range slots.
This proves the substitution and Separation body premises.
[Replacement](TimeTravelZF/TripAgreementWidthReplacement.lean) applies the
Separation proof to the filter at parameter count k+1. At each new witness,
both the ambient width and the available slot count increase by one. The
lookup handles the empty fibre and the successful hit separately. Two
applications of uniqueness identify the outputs at slots 4 and 1.
[Initialization](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackInitialize.lean)
now derives Running directly from the checked refutation. The initial tape,
geometry and clear archive are supplied by enter. [Back.fixed](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackFinite.lean)
constructs a PRA proof for each externally fixed prefix length with a free
proof code. Both ordinary and special returns supply legality at the final
stage. The recursion over lengths runs in Lean. A single PRA derivation
with the length free remains open.

[Uniform.Selection](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackSelection.lean)
reduces uniform induction to finite lists of seed and update candidates
and a proof that a successful check implies legality one step ahead.
The selector tests each candidate in PRA. The output term uses no choice.
Lean choice recovers a derivation from Nonempty in the membership proof.
The joint numerical test now covers both kinds of states. Each accepted
state proves legality one step ahead. [Actions.advance](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackActions.lean)
selects the appropriate case after decoding the current witness. The
[special return handler](TimeTravelZF/TripAgreementProofTreeDepthLedgerSealBackPending.lean)
now supplies a finite output list for all minimum, insertion, collection
and regularity cases. The ordinary scanner still needs its output list.

The [depth check](TimeTravelZF/TripAgreementProofTreeDepthDispatch.lean)
compares each quoted address with the number of available object
bindings. A repeated address can occur under different binders.
The [return rule](TimeTravelZF/TripAgreementProofTreeDepthReturn.lean)
retrieves the check for the selected occurrence. For saved roots the
caller must still establish the binding count.

For [cuts and context restriction](TimeTravelZF/TripAgreementProofTreeDepthQuoted.lean)
the running state tracks the proof trees, the physical tape and the
saved frames together. Each ordinary frame is checked against its
original mark. [Resumption](TimeTravelZF/TripAgreementProofTreeDepthResume.lean)
uses the restored page width to recover this bound and the saved
credit to resume execution. This result requires a successful landing
and a nonzero destination. The [clash and pair](TimeTravelZF/TripAgreementProofTreeDepthArrive.lean)
and [two instantiation rules](TimeTravelZF/TripAgreementProofTreeDepthInstances.lean)
now supply such landings from validated library paths. The object
case also uses the depth bound. [Unpacking and witness introduction](TimeTravelZF/TripAgreementProofTreeDepthUnary.lean)
preserve the same invariant. The [logical dispatch theorem](TimeTravelZF/TripAgreementProofTreeDepthLogical.lean)
combines these rules. Its one-step legality corollary still requires
the source scanner and nonlogical leaves. Continuing after a zero
destination also requires the special instruction proof.

The [graph cases](TimeTravelZF/TripAgreementProofTreeDepthGraphCases.lean)
now discharge operations 10 through 16. Each builds the atomic
argument from the physical command and invokes the selected denial.
The returned proof goes through the same copy check as a logical
return. [Drawing witnesses](TimeTravelZF/TripAgreementProofTreeDepthDrawCases.lean)
covers operations 17 and 21. The new object is in range on the
enlarged board and its graph contains the reflexive edge needed
to certify the existential argument. The other axiom instructions
remain separate.

[Number witnesses in row rules](TimeTravelZF/TripAgreementProofTreeDepthRowCases.lean)
cover instructions 22 and 24. The [shift proof](TimeTravelZF/TripAgreementProofTreeDepthShift.lean)
checks the compiled lift under a number binder. The present positive
leaf test alone does not bound the slots of a row. In particular,
instruction 25 can extract an object from a suffix of such a row.
[Operation 25](TimeTravelZF/TripAgreementProofTreeDepthSmaller.lean)
now has a conditional replay proof. The [range lemmas](TimeTravelZF/TripAgreementProofTreeDepthChains.lean)
preserve slot bounds under a draw, a paste, a restoration and both
suffix operations. [Reflexivity](TimeTravelZF/TripAgreementProofTreeDepthDiagonal.lean)
holds at every in-range handle on initial, drawn and pasted boards.
The outstanding step is to propagate the range test through every
positive proof and saved occurrence.

A [bank certificate](TimeTravelZF/TripAgreementProofTreeDepthBank.lean)
records the two consecutive roofs that authorize later draws. The
second supplies a ceiling for the first. The proof checks creation,
translation and restoration of this edge. [Supply](TimeTravelZF/TripAgreementProofTreeDepthSupplyReturn.lean)
replays instruction 23 given the certificate, and [the trail proof](TimeTravelZF/TripAgreementProofTreeDepthTrail.lean)
checks the output slots for any requested level, including zero.
[Saved pages](TimeTravelZF/TripAgreementProofTreeDepthPage.lean)
preserve both the bank ceiling and the slot bounds across a cut,
a change of archive and restoration.

The [recursive inspection](TimeTravelZF/TripAgreementProofTreeDepthInspect.lean)
checks positive evidence at each active proof-tree node. Membership
evidence has a slot bound when it carries the slot tag. A seal does
not justify a row read. The [context check](TimeTravelZF/TripAgreementProofTreeDepthInspectContext.lean)
retrieves the certificate for the selected occurrence.
[Dispatch](TimeTravelZF/TripAgreementProofTreeDepthInspectCases.lean)
now includes instructions 23 and 25 given this check and graph
reflexivity. Preserving the check throughout replay and distinguishing
membership targets at instructions 22 and 24 remain open.
[Induction on the proof code](TimeTravelZF/TripAgreementProofTreeDepthTransportStep.lean)
preserves inspection of unchanged trees through draws, saving a
page, changing its surrounding archive and restoring it.
[Copy induction](TimeTravelZF/TripAgreementProofTreePathCopyInduction.lean)
proves ordinary validity together with an implication from inspection
of the argument to inspection of the reconstructed tree. At a
[return](TimeTravelZF/TripAgreementProofTreeGuardReturn.lean)
the check of the saved tail comes from the same archive index as
the ordinary proof certificates. The combined invariant still needs
to cover the other instructions and the initial source translation.

A [change of frame](TimeTravelZF/TripAgreementProofTreeDepthRebind.lean)
preserves inspection by induction on the original code. For
[rebuilding](TimeTravelZF/TripAgreementProofTreeDepthRebuild.lean),
the target formula determines the recursion. Compatibility of the
source with that formula suffices in both directions of substitution.
This gives the inspection rules for pairs, opening either kind of
witness, and supplying either kind of instance.

[Graph rules](TimeTravelZF/TripAgreementProofTreeGuardGraph.lean)
reuse the selected membership evidence under equality, even when
it is sealed. [Draw and supply rules](TimeTravelZF/TripAgreementProofTreeGuardDraw.lean)
check the newly constructed proof before returning to the saved page.
For [row reads](TimeTravelZF/TripAgreementProofTreeGuardRead.lean)
the slot tag on the selected membership evidence remains a hypothesis.

The [arithmetic dispatch](TimeTravelZF/TripAgreementProofTreeDepthCalcCases.lean)
handles instructions 27 and 29–32, including both predecessor cases.
[Instruction 28](TimeTravelZF/TripAgreementProofTreeDepthCalcFinish.lean)
is impossible given truth of the numerical equations in the current
context. Establishing that truth throughout replay remains open.
Under the stated invariant hypotheses, the quoted cases left for
one-step legality are insertion, collection, regularity and least
number. The legacy scanner and special returns remain separate.

[Arithmetic facts](TimeTravelZF/TripAgreementProofTreeDepthTruth.lean)
are read from the closed numerical label used by the caller comparison.
The [gap proof](TimeTravelZF/TripAgreementProofTreeDepthTruthGap.lean)
checks the actual witness obtained by subtraction and predecessor,
and recovers strict inequality from any checked witness.
The [archive check](TimeTravelZF/TripAgreementProofTreeDepthTruthReturn.lean)
transports the current facts at cuts and returns. It checks numerical
atoms at the root and immediately under a number binder. Deeper
positive nodes still need recursive checking. The resulting
[one-step rule](TimeTravelZF/TripAgreementProofTreeDepthTruthCases.lean)
uses these checks to exclude instruction 28 at the selected site.

[Certificate assembly](TimeTravelZF/TripAgreementProofTreePathOutput.lean)
transfers validity from a reconstructed node to the output of the
primitive recursive assembler, given the packed request and its
child equations. The [request decoder](TimeTravelZF/TripAgreementProofTreePathRequests.lean)
computes the two pair requests and the object and number binder
requests. Preservation of the full invariant along these paths is
still open.

[Opening numerical terms](TimeTravelZF/TripAgreementFusionTerm.lean)
proves in PRA that closing under one extra number binder and filling
the exposed slot gives the same term code as closing with the witness
prepended. The induction covers arbitrary codes and variable depth.
[Formula opening](TimeTravelZF/TripAgreementFusionInduction.lean)
extends the same identity through nested binders. Its openBoth
derivation preserves agreement for arbitrary coded bodies when both
frames receive the same numerical witness.
[Child invariants](TimeTravelZF/TripAgreementProofTreeInvariant.lean)
combine this with the rank, compatibility and walk checks.
[Recursive certificate reconstruction](TimeTravelZF/TripAgreementProofTreePathCopyInduction.lean)
proves the guarded induction for the full output. The binary program
[applyCode](TimeTravelZF/TripAgreementProofTreePathCopyApply.lean)
takes the denial certificate and the argument certificate. Its PRA
derivation applyValid proves that the sent argument checks at the
receiver's saved formula and frame on the restored board, with the
same archive log.

[Context selection](TimeTravelZF/TripAgreementProofTreeContextMirror.lean)
links certificates and saved packets at each context position.
[Return from a clash](TimeTravelZF/TripAgreementProofTreeContextResume.lean)
uses these links to check that the proof and replay instruction select
the same receiver. The [archive](TimeTravelZF/TripAgreementProofTreeStoreClash.lean)
supplies the saved tail at the selected index and transports it to the
restored board. Scoped cuts save the current certificates. Insertion
and collection triggers reserve empty slots to preserve the indexing.
[Changing control fields](TimeTravelZF/TripAgreementProofTreeReframeInduction.lean)
lets the compiler combine proofs saved at different instructions when
their object and number bindings agree. The recursive program preserves
the packet pointer and commutes with both binder extensions.
[Pair instructions](TimeTravelZF/TripAgreementProofTreeStorePairs.lean)
can send a newly assembled argument to a saved receiver or expose
both children of an existing pair. For a fixed library formula, the
[numerical instructions](TimeTravelZF/TripAgreementProofTreeNumericSteps.lean)
rebuild the certificates for lifting and instantiation. The context
lift preserves the link to each existing packet.
[Object instructions](TimeTravelZF/TripAgreementProofTreeObjectSteps.lean)
use the same context traversal. At each free slot the renaming must
preserve the handle and the bit indicating whether the slot exists.
[Four return instructions](TimeTravelZF/TripAgreementProofTreeStoreReplay.lean)
now produce a synchronized tape with a legal prefix, checked certificates,
a destination test and reflexive object bindings on the restored board.
These derivations require the log's site checks. The object instance
also uses the current binding count and reflexivity, with preservation
lemmas for draws and extensions. The global replay induction remains open.

The [PRA-Prover pilot](pilot/README.md)
checks a separate translation on child selection.

This is a Lean 4 formalization in progress of Theorem 1.1 of *From draw and
time-travel to arithmetic reflection for ZF*. The full theorem remains open here.

[ReplayComplete](TimeTravelZF/ReplayComplete.lean) proves in Lean that
every finite prefix of the strategy generated from an accepted ZF
contradiction script is legal. All instruction cases are discharged.
The numerical strategy code and the derivation of this result in PRA
are still required.

The first reduction uses a single primitive recursive schedule with a proof-code
parameter. Its stopping instance should yield consistency and Π⁰₁ reflection over
PRA. The second reduction uses arithmetic maximality on legal histories. For this
extension U the final target is a primitive recursive function f together with a
PRA proof that f(e) is a U-proof of the corresponding reflection sentence for
every arithmetic formula code e.

## Iterated Mahlo extension

[MahloGame](TimeTravelZF/MahloGame.lean) implements the separate game of
*Returning below the key*, §2. Slot zero is the permanent boundary. Its
copies coincide, while ordinary slots on the two sides of a trip remain
distinct individuals. A mark stores a ceiling coordinate on the original
page. [MahloTravel](TimeTravelZF/MahloTravel.lean) checks the first example
by execution and proves general lemmas about the three travel generators.
This extension reuses the pinned graph closure. The translation from
ZFC with iterated Mahlo cardinals, its PRA reduction and the termination
and rank arguments remain open. The manuscript's consistency implication
does not supply the full arithmetic reflection generator.

## Reproducing the checks

```sh
git clone --recurse-submodules https://github.com/hcsoso/time-travel-zf-lean.git
cd time-travel-zf-lean
lake build
lake env lean Audit.lean
lake env lean AuditAll.lean
```

Lean 4.36.0 is pinned. For an existing checkout, run
`git submodule update --init` first. The aggregate module is `TimeTravelZF.lean`.
`Audit.lean` lists the trust dependencies of selected results. `AuditAll.lean`
checks every declaration loaded from the project and `Dots.Graph`, including
private and generated ones. It fails on dependencies outside `propext`,
`Quot.sound` and `Classical.choice`. An axiom audit does not discharge the
explicit hypotheses of the theorems.

## What has been checked

* [Game](TimeTravelZF/Game.lean) implements the paper's game. A trip records its
  pivot witness. The two summands on a trip are numbered consecutively, past
  first. [Archive](TimeTravelZF/Archive.lean) proves that histories of every
  successful replay refer to the correct saved pages and point equality
  preserves birth ticks.
* [ConcreteReturn](TimeTravelZF/ConcreteReturn.lean) proves the two gluings for
  a membership certificate and Collection on the board.
  [DrawReturn](TimeTravelZF/DrawReturn.lean) treats an intervening legal suffix.
  [Minimum](TimeTravelZF/Minimum.lean) checks the adjacent pairs used for a
  minimum search.
* [Induction](TimeTravelZF/Induction.lean) constructs legal histories at budget
  m+1 and derives ordinary induction from maximality on families of failures.
* [Signed](TimeTravelZF/Signed.lean) generates the numerical clauses of §8 and
  verifies them at each subformula occurrence. [Applications](TimeTravelZF/Applications.lean)
  uses the signed interpretation and a projected family of histories. The
  deterministic and arithmetic arguments both require local progress.
* [Arithmetic](TimeTravelZF/Arithmetic.lean) adapts the general PR programs and
  first-order proof rules from the arithmetic kernel of
  [finite-order-bms-lean](https://github.com/hcsoso/finite-order-bms-lean/tree/85d2b21de503149917622eb8feb897254644207e/FiniteOrderBMS).
  [Stopping](TimeTravelZF/Stopping.lean) constructs object-level proofs of
  uniform finite prefixes and the ensuing consistency implication, conditional
  on PRA derivations of the initial and successor invariants.
* [SetCodes](TimeTravelZF/SetCodes.lean) connects numerical ZF proof codes to
  [proof scripts](TimeTravelZF/SetProof.lean) with the fixed axioms, Separation
  and functional Replacement. [TranslationCheck](TimeTravelZF/TranslationCheck.lean)
  checks the arithmetic translation semantically under its hypotheses on omega.
* [ArityProgram](TimeTravelZF/ArityProgram.lean) verifies a primitive recursive
  program for arithmetic formula recognition on every numerical input.
  [ProperProgram](TimeTravelZF/ProperProgram.lean) checks strict extension on
  encoded histories. [EvaluationProof](TimeTravelZF/EvaluationProof.lean)
  constructs a PRA derivation of a fixed program's value on numerals.
* [Schemes](TimeTravelZF/Schemes.lean) specifies the two termination principles.
  [Reflection](TimeTravelZF/Reflection.lean) derives the final object deduction
  from local proof obligations and gives its meaning under representation
  hypotheses. [PiOne](TimeTravelZF/PiOne.lean) uses a separate hypothesis
  producing a proof of contradiction from a bounded counterexample.

## Which computations are now primitive recursive?

[Checker](TimeTravelZF/Checker.lean) supplies the actual programs for proof
checking and refutation. The correctness theorems quantify over every input
code. A pending branch stores its proof code, variable count and context.
Processing one branch lowers the sum of pending proof codes, so the input code
bounds the number of steps. A nonempty stack at the end is a rejection, even
if every remaining code is zero. The [numerical rules](TimeTravelZF/RuleProgram.lean)
implement all eleven cases, including the schema and eigenvariable checks.
[ScriptScope](TimeTravelZF/ScriptScope.lean) proves that an accepted proof
or refutation keeps every variable in scope. At the equality leaves the
required bounds follow from membership in the current context.

[ReflectionCodes](TimeTravelZF/ReflectionCodes.lean) instantiates both function
symbols of the reflection sentence. The translation accepts a formula with at
most one free variable. The [term program](TimeTravelZF/ValueProgram.lean)
keeps the two result positions distinct, and the [formula program](TimeTravelZF/FormulaProgram.lean)
shifts the index of omega under a binder. Invalid inputs return zero.
[ClosedProof](TimeTravelZF/ClosedProof.lean) constructs a PRA deduction of the
correct sign for each closed quantifier-free instance. This includes the
ground proof-checking premise of reflection.

[TupleReflection](TimeTravelZF/TupleReflection.lean) extends the statement
to any finite number of parameters. The proof code occupies slot zero, then
come the parameter variables in order. Adding a parameter puts its numeral
binder outside the preceding ones. The translation program also covers the
empty tuple. For a singleton it produces exactly the original conclusion
code. [Closure](TimeTravelZF/Closure.lean) universally closes formulas and
open proofs in both arithmetic calculi.

[BoardCodes](TimeTravelZF/BoardCodes.lean) computes the exact initial state
for every budget. [ReplayProgram](TimeTravelZF/ReplayProgram.lean) reduces
replay of arbitrary history codes to the two local board operations.
[ListPrograms](TimeTravelZF/ListPrograms.lean) supplies numerical lookup and traversal.
[CompanionProgram](TimeTravelZF/CompanionProgram.lean) checks companions and
the two graph relations. [CarryProgram](TimeTravelZF/CarryProgram.lean)
computes the slot list after a trip, including the history shifts and credit cap.
[EdgeSelect](TimeTravelZF/EdgeSelect.lean) enumerates edges in row order.
[Saturate](TimeTravelZF/Saturate.lean) computes the exact code of
`Dots.Graph.saturate` for arbitrary glue and arrow lists. The first closure
identifies vertices. A strict step must use a supplied arrow between the
two equivalence classes. The second closure concatenates these steps.
[Ceilings](TimeTravelZF/Ceilings.lean) filters the slots above the base
to get the roofs used by Draw.

[BirthGraph](TimeTravelZF/BirthGraph.lean) computes the graph after
each birth, including both an insertion above a base and a new roof.
[Birth](TimeTravelZF/Birth.lean) also saves the old page, sets the new
dot's tick to the old archive length and preserves the controls.
[DrawIteration](TimeTravelZF/DrawIteration.lean) proves both repeated updates.
[DrawProgram](TimeTravelZF/DrawProgram.lean) checks both guards and implements
the refill and the two runs. Its correctness equation covers rejected draws.
[ZipProgram](TimeTravelZF/ZipProgram.lean) pairs histories up to their
shorter length. [PasteProgram](TimeTravelZF/PasteProgram.lean) computes
the two gluings and the strict bridge, then restores the past controls.
[TripProgram](TimeTravelZF/TripProgram.lean) checks each lookup and guard
before returning the code of the resulting state.

[ConcreteReplay](TimeTravelZF/ConcreteReplay.lean) combines the two equations
into `boardMoves`. For every budget and every natural number supplied as a
history code, `legal_correct` proves that the numerical program accepts
exactly when `legalCode` does. The stopping scheme tests prefixes of an
individual stream. History induction tests arithmetic families of histories.
Neither correctness equation establishes the corresponding principle.

[ObjectTranslation](TimeTravelZF/ObjectTranslation.lean) substitutes arbitrary
binary formulas for the two source atoms and proves compatibility with
renaming and binding. [TemplateCongruence](TimeTravelZF/TemplateCongruence.lean)
reduces equality replacement to congruence for those two formulas.
[InterpretScript](TimeTravelZF/InterpretScript.lean) recursively transforms
all eleven script constructors. [AuxInterpret](TimeTravelZF/AuxInterpret.lean)
implements every required rule, including all nine ZF axiom families.
`Aux.compileCode` takes a natural number and returns an optional derivation
of the empty sequent in the auxiliary calculus. `Aux.compileCode_exact`
proves that it returns a derivation exactly when the numerical ZF
contradiction checker accepts. `Aux.translateCode` takes a checked proof
of a sentence to a derivation refuting its translated negation.
These are Lean functions on syntax. Their numerical implementation and
the proof of correctness inside PRA remain open.
[AuxInput](TimeTravelZF/AuxInput.lean) connects the primitive recursive
refutation test to this interpreter and accepts the proof-checking premise
for arithmetic reflection at any well-scoped tuple. It yields the proof
tree for the translated set sentence. The arithmetic transfer below
then gives the corresponding deduction on the number sort.

[Bisimulation](TimeTravelZF/Bisimulation.lean) supplies the two fixed
formulas and checks the orientation of both matching clauses.
[LocalCoding](TimeTravelZF/LocalCoding.lean) restricts a formula to a
bounded square using two covers and pure Separation.
[QuotientChecks](TimeTravelZF/QuotientChecks.lean) checks equivalence,
congruence and Extensionality under explicit assumptions on raw membership.
These are semantic checks.

[AuxSyntax](TimeTravelZF/AuxSyntax.lean) separates object and number
variables. [AuxRules](TimeTravelZF/AuxRules.lean) implements a fragment
of the one-sided calculus of §4 as finite derivation trees. Its object
construction rule accepts a pure matrix with unrestricted parameters.
[AuxBounds](TimeTravelZF/AuxBounds.lean) gives derived rules for choosing
a roof, inserting a set and comparing two universal assertions.
[AuxSeparation](TimeTravelZF/AuxSeparation.lean),
[AuxCover](TimeTravelZF/AuxCover.lean) and
[AuxPairs](TimeTravelZF/AuxPairs.lean) derive the four raw bounds used
above. The cover witness is fixed before introducing the subset.

[PairCoordinates](TimeTravelZF/PairCoordinates.lean) recovers the two
coordinates of an ordered pair without raw Extensionality.
[BoundedOrdered](TimeTravelZF/BoundedOrdered.lean) constructs a representative
inside the second cover. [RawTransport](TimeTravelZF/RawTransport.lean)
transfers a pure test along both coordinate equalities.
[RelationCoding](TimeTravelZF/RelationCoding.lean) uses these derivations
to obtain a relation code for every pure matrix on a bounded square.
[Diagonal](TimeTravelZF/Diagonal.lean) takes the matrix to be raw equality
and proves that the resulting code on a transitive envelope witnesses
interpreted reflexivity.
[JoinMatches](TimeTravelZF/JoinMatches.lean) codes the relation obtained
by joining two bisimulations at a common right coordinate.
[InterpretedEquality](TimeTravelZF/InterpretedEquality.lean) uses the join
to derive symmetry and transitivity. [InterpretedMembership](TimeTravelZF/InterpretedMembership.lean)
then derives congruence in both arguments of each interpreted atom.

[InterpretedExtensionality](TimeTravelZF/InterpretedExtensionality.lean)
derives the translated Extensionality axiom in the auxiliary calculus.
On a transitive envelope, code the pairs that agree on interpreted members.
A raw member of one endpoint gives an interpreted member of the other.
Opening that membership supplies a raw reply that is equivalent to the
challenge. Congruence gives agreement for the new pair, and transitivity
of the envelope keeps both objects in the coded domain.

[AuxInterpret](TimeTravelZF/AuxInterpret.lean) supplies the logical rules
for the structural translation, including fresh object introduction at
depth zero. It handles both atomic cases, Extensionality, and the
[Empty Set and Pairing](TimeTravelZF/InterpretedPairs.lean) derivations.
Empty Set uses raw Separation with a contradictory condition. Pairing
uses raw equality to substitute in the interpreted equality formula.

[Union](TimeTravelZF/InterpretedUnion.lean) takes a raw union inside a
transitive envelope. In the reverse direction, transport the inner
membership to the actual representative of the intermediate set.

[Power Set](TimeTravelZF/InterpretedPowerSet.lean) fixes a roof above
`a` and separates out the raw subsets of `a` inside it. Given a later
interpreted subset `X`, insert a representative `q` whose raw members
are the raw members of `a` that belong to `X` in the interpretation.
[Agreement](TimeTravelZF/PowerAgreement.lean) proves that `q` and `X`
have the same interpreted members, so Extensionality identifies them.
Only `q` needs to lie inside the roof.

[Separation](TimeTravelZF/InterpretedSeparation.lean) handles every
well-scoped matrix and parameter count. When interpreted membership
supplies a raw representative, [formula transport](TimeTravelZF/AuxTransport.lean)
changes the argument of the test while retaining all its parameters.
The proof uses the logical rules independently of any axiom cases.

[Regularity](TimeTravelZF/InterpretedRegularity.lean) separates the
interpreted members inside a transitive envelope. A raw minimal element
of that set is interpreted minimal because a common interpreted member
would have a representative in the same envelope.

[Collection](TimeTravelZF/AuxCollection.lean) derives rules for choosing
one collecting set and obtaining a witness for a later input from it.
The auxiliary calculus includes equations (3) and (4) of the paper as
raw axiom rules. Their replay handlers are verified below.

[Replacement](TimeTravelZF/InterpretedReplacement.lean) uses interpreted
Separation on the collecting set. The test asks whether the candidate
is an output at some interpreted member of the domain. For any such
output, [transport](TimeTravelZF/CollectedOutput.lean) moves its input to
a raw representative. Collection finds another output for that same
input inside the collecting set. [Functionality](TimeTravelZF/FunctionalImage.lean)
identifies both outputs with the one named by the uniqueness premise.
All parameters are preserved, including when there are none.

[Infinity](TimeTravelZF/InterpretedInfinity.lean) uses the bank as its
witness. [Row equivalence](TimeTravelZF/RowEquivalence.lean) applies
mixed least number to a putative index carrying two inequivalent
representatives. A challenge to agreement gives a smaller such index.
[Number order](TimeTravelZF/NumberOrder.lean) derives the four order
facts needed for the zero and successor rows, using finite arithmetic
[certificates](TimeTravelZF/CalculationSound.lean). [Bank successor](TimeTravelZF/BankSuccessor.lean)
passes from a labeled representative to an arbitrary equivalent object.
The row predicate occurs in mixed induction and stays out of the pure
object construction scheme.

[NoSelf](TimeTravelZF/NoSelf.lean) applies raw Regularity to the objects
equivalent to a given object within a transitive envelope. This excludes
interpreted self-membership and proves that strictly ordered indices
have inequivalent representatives.

[Mixed induction](TimeTravelZF/MixedInduction.lean) derives an induction
rule with arbitrary parameters from least number. The proof tracks both
the minimum and its predecessor. [Comparability](TimeTravelZF/Comparable.lean)
uses it to rule out a least number incomparable with another number.
[Row reflection](TimeTravelZF/RowReflection.lean) then identifies interpreted
equality and membership with numerical equality and strict order.
[Representatives](TimeTravelZF/Representatives.lean) extends the result
to objects equivalent to labeled rows.

[Inductive rows](TimeTravelZF/InductiveRows.lean) proves that every inductive
set contains every row. Thus the bank witnesses the translated least
inductive set formula. [Omega coverage](TimeTravelZF/OmegaCoverage.lean)
shows that every least inductive set has exactly the representatives as
its interpreted members. The proof permits a different bank when choosing
the index of a given member.

[Successor](TimeTravelZF/RepresentativeSuccessor.lean) identifies the empty
ordinal with representatives of zero. Given a representative of a number,
its interpreted successors are exactly the representatives of the next
number. The proof keeps the predecessor fixed while changing the output
to an equivalent row. [Numerals](TimeTravelZF/NumeralRows.lean) iterates
this construction for the actual ZF numeral formula in both directions.
[Variables](TimeTravelZF/VariableRows.lean) treats input slots and connects
the numeral construction with term evaluation at arbitrary offsets.

[Graph transport](TimeTravelZF/GraphTransport.lean) lets a deduction change
the index of an entry while retaining its graph and value. It works under
arbitrary numerical binders. [Graph functionality](TimeTravelZF/GraphFunctionality.lean)
then identifies the output of a given graph from an entry at any equivalent
terminal index.

To extend a graph by one entry, we first need to exclude any old entry
at the new index. [Coordinate uniqueness](TimeTravelZF/GraphCoordinates.lean)
and [domain coverage](TimeTravelZF/GraphDomain.lean) give this exclusion
even when an entry and the coverage proof use different decompositions
of the same ordered pair. [Adjunction](TimeTravelZF/GraphAdjunction.lean)
constructs the enlarged set by pure Separation in a transitive envelope.
[The entry law](TimeTravelZF/AddedEntries.lean) characterizes its entries
as the old ones together with those equivalent to the new pair.

[Functionality](TimeTravelZF/ExtendedFunction.lean) and
[coverage](TimeTravelZF/ExtendedGraph.lean) show that adjoining a pair
at the successor gives a graph on the enlarged domain.
[Pair witnesses](TimeTravelZF/TracePairs.lean) and the
[one-pair graph](TimeTravelZF/InitialGraph.lean) supply the objects
needed by the trace construction.

[The base case](TimeTravelZF/TraceBase.lean) and
[the successor case](TimeTravelZF/TraceGrowth.lean) are deductions for
the translated ZF addition and multiplication formulas. The successor
case assumes a trace ending at the previous value and a correct value
update. It keeps earlier transitions and uses functionality at the
old endpoint for the new one. The multiplication update requires
addition with the previous value as its first operand.

[Numerical induction](TimeTravelZF/TraceConstruction.lean) supplies
these premises for any representatives of the two inputs and the
correct arithmetic result. At a least failure, the predecessor trace
exists even for fresh representatives chosen in the deduction. Extending
it contradicts the failure. This gives addition first and then
multiplication.

Conversely, how do we read a trace supplied by the translation? The
[bounded induction](TimeTravelZF/TraceBounds.lean) rules out a first
index at or below the endpoint with no correct entry. Each entry can
use its own representative of the index. For a successor, the preceding
index is strictly below the endpoint, so the trace must supply a
[transition](TimeTravelZF/ReadTransition.lean). Only at the endpoint
do we need functionality to identify the resulting value with the
specified output. [Trace extraction](TimeTravelZF/TraceExtraction.lean)
implements this argument for both operations in the mixed calculus.

## From a checked ZF proof to an arithmetic deduction

[Term transfer](TimeTravelZF/TermTransfer.lean) tracks the offset of
each arithmetic input under fresh witnesses. At an existential quantifier,
[quantifier transfer](TimeTravelZF/QuantifierTransfer.lean) gives a number
for each object witness in the least inductive set and an object for each
number. This yields [both directions](TimeTravelZF/FormulaTransfer.lean)
for every formula with sufficiently many input slots.

[Tuple transfer](TimeTravelZF/TupleTransfer.lean) opens the last parameter
first, so slot zero receives the first parameter. Given acceptance of a
ZF proof of the translated sentence, [checkedSigned](TimeTravelZF/GroundInstance.lean)
constructs an auxiliary refutation of the negated arithmetic instance.
The instance is closed and its signed semantics agrees with the original
formula evaluated on the tuple. Deriving arithmetic truth from such a
refutation still requires the game argument.

[CompilerInput](TimeTravelZF/CompilerInput.lean) produces explicit trees
for both kinds of input. Insertion rules expose the two possible failures
separately. Numerical rules expose the predecessor cases and the gap
witness for strict order. The original rules follow as derived deductions.
[AuxTree](TimeTravelZF/AuxTree.lean) checks each child against its required
context and recovers a deduction from every accepted tree. Repeated
assumptions can share an evidence slot. These trees are Lean data. A
numerical implementation with a proof of correctness in PRA remains open.

[ReplayBody](TimeTravelZF/ReplayBody.lean) stores bound indices separately
from assigned points and numbers. Opening a stored body evaluates any newly
closed arithmetic expressions and agrees with extending the assignment.
[ReplayMatch](TimeTravelZF/ReplayMatch.lean) proves that equal instances
have equal transport grades and remain equal on opening with matching
witnesses. Its comparison uses the first member of each graph equivalence
class. The caller must supply in-range dots on a saturated graph.

[Graded](TimeTravelZF/Graded.lean) proves the credit bounds for draws
and both inclusions of a trip. [SavedPair](TimeTravelZF/SavedPair.lean)
tracks consecutive roofs from one legal draw. Returning restores the
intermediate page and controls. A seal can be carried at grade zero and
opened with a separately funded key. [ReplayAlignment](TimeTravelZF/ReplayAlignment.lean)
proves that the member and all the birth coordinates give the same
formula instance on the output board.

[ReplayValue](TimeTravelZF/ReplayValue.lean) defines finite evidence and
recursive validity relative to an instruction table. [ReplayTransport](TimeTravelZF/ReplayTransport.lean)
proves the graded transport lemma for these records. The executable
[call](TimeTravelZF/ReplayCall.lean) extracts the pivot from the marker
history and restores all assumptions with the argument in slot zero.
[ReplayPositive](TimeTravelZF/ReplayPositive.lean) checks ordinary choice
and resumption against a finite list of branch signatures. [ReplaySeal](TimeTravelZF/ReplaySeal.lean)
proves the two legal trips of the first insertion failure given its
incoming certificates.

[CutSites](TimeTravelZF/CutSites.lean) lays out positive cut continuations
in preorder. Each table row points to a checked child with its nested
table immediately following. [CutStep](TimeTravelZF/CutStep.lean) verifies
the negative step and the resumed positive child. [ReplayStart](TimeTravelZF/ReplayStart.lean)
links a checked contradiction to the initial active state and verifies
complementary closure. Structural rules, conjunction unpacking and
[both witness rules](TimeTravelZF/ReplayWitness.lean) advance the history
with a padding draw. [LowerLogic](TimeTravelZF/LowerLogic.lean) converts
negative logical rules into cuts and terminal calls. The compiler
recomputes addresses, heights and cut grades on the transformed tree.
[ReplayDriver](TimeTravelZF/ReplayDriver.lean) proves one-move progress
for the logical rules, seven graph rules, six arithmetic rules and
three [row and bank rules](TimeTravelZF/RowCall.lean). An immutable bit
per birth distinguishes roofs from inserts across all archived pages.
This excludes roof certificates at bank and row points. Inspecting
the history of the marker excludes sealed inserts at those points.

[BankSupply](TimeTravelZF/BankSupply.lean) adds the three ordinary draw
rules via `build`. The bank uses three consecutive roofs so that the
middle roof admits a draw. A request for n draws n + 1 inserts below
that roof and returns the last one with its full row of predecessors.

[TriggerCredit](TimeTravelZF/TriggerCredit.lean) bounds credit on all
live and archived dots. Insertion and collection each start with a
denial of grade s + 3 for an embedded formula of grade s. This supplies
the credit needed by each choice. [TriggerValue](TimeTravelZF/TriggerValue.lean)
checks the witness formulas, including transport of the first denial
through the second choice.

[InsertCall](TimeTravelZF/InsertCall.lean) and
[CollectionCall](TimeTravelZF/CollectionCall.lean) construct the witnesses
and call the original denials. [TriggerGate](TimeTravelZF/TriggerGate.lean)
checks the saved slots against the page before the final roof. Both
constructions pass the test. On a later challenge, the test guarantees
a single argument and the support needed for the return.
[TriggerReturn](TimeTravelZF/TriggerReturn.lean) verifies the first trip
for a missing member or collection failure, including the identification
of every earlier parameter.

Both delayed Separation challenges now have executable responses.
[LeftCall](TimeTravelZF/LeftCall.lean) uses the birth label to rule out
simple membership certificates. It opens the seal and calls the denial
of the defining formula at the same point. [RightCall](TimeTravelZF/RightCall.lean)
restores the insert, carries the supplied argument to the new board and
stores the proof on a fresh page before calling the membership denial.
The argument can be younger than the insert.

[CollectionResponse](TimeTravelZF/CollectionResponse.lean) handles a
witness that may lie outside the collecting roof Q. The entry test
requires every parameter to precede the first roof p, since p's history
omits p itself. The first return places the argument below the restored
p. After a draw, the second trip places the restored witness below the
future Q. It matches the argument by strict order and the parameters
by history. The resulting membership and matrix proofs answer the denial.

[RegularCall](TimeTravelZF/RegularCall.lean) starts regularity with an
unset pointer. The ordinary cut test checks this on its saved page.
The regularity entry instead checks that the saved pointer names the
candidate. An overlap challenge supplies a strictly lower member, so
the next refill is legal even if no padding draw is needed.

[MinimumStack](TimeTravelZF/MinimumStack.lean) makes the earlier choices
explicit. The single draw for k creates k + 2 roofs. On the page through
roof j, the saved inputs consist of the original denial and the denials
for every index below j. The next roof makes the pair for j available.
[MinimumChoice](TimeTravelZF/MinimumChoice.lean) proves that a challenge
supplies a strictly smaller i and a proof of P(i). Entry i + 1 in the
saved list gives the required denial. This also excludes challenges at
zero. The construction may duplicate saved evidence.

[ReplayStages](TimeTravelZF/ReplayStages.lean) extracts the move at index
i from the history after i + 1 blocks. [ReplayComplete](TimeTravelZF/ReplayComplete.lean)
discharges the progress hypothesis for all 33 rules and special entries.
`script_prefixes` starts from a checked script, while `finite_prefixes`
uses its numerical contradiction predicate. `consistency_of_schedule`
assumes stopping for this particular Lean strategy at its computed budget.
`consistency_of_implementation` requires an arithmetic program implementing
the stream before it can use the corresponding arithmetic stopping instance.
These results concern Lean evaluation. Neither is an object-level PRA proof.

## Numerical scheduling

[BatchProgram](TimeTravelZF/BatchProgram.lean) uses a newest-first tape.
Folding the tape executes the oldest move first, including every move
in a multiple-move instruction. The conversion to the history code used
by the stopping scheme and the chronological read operation are verified.

[ScheduleProgram](TimeTravelZF/ScheduleProgram.lean) constructs a numerical
schedule given two programs. The first initializes the annotation. The
second emits a batch of moves and the next annotation. The driver itself
updates the board, appends the batch and selects move i at stage i + 1.
[ScheduleReduction](TimeTravelZF/ScheduleReduction.lean) proves the
semantic consistency implication under these local implementation
conditions at the computed budget for accepted proofs.

[ScheduleEquations](TimeTravelZF/ScheduleEquations.lean) gives open PRA
proofs for the zero and successor equations of both recursions and for
reading the move and appending it to the history. It remains to supply
the proof-code compiler, a numerical invariant
and PRA proofs of initial validity and preservation.

How does a saved denial resume execution? [EvidenceProgram](TimeTravelZF/EvidenceProgram.lean)
shifts the live evidence by the marker's history length. A seal or a saved
entry moves only its two external coordinates. [CallProgram](TimeTravelZF/CallProgram.lean)
prepends the shifted argument to the unchanged saved inputs and emits a trip.
[DispatchProgram](TimeTravelZF/DispatchProgram.lean) selects the saved special
entry or reads the positive continuation from the site table. For each successful
call followed by dispatch, `eval_invoke` verifies the numerical batch, control
and resulting board. The theorem assumes the table is supplied in a common
encoding of trees with contexts.

Where does the table come from? [InstructionCode](TimeTravelZF/InstructionCode.lean)
stores each instruction with its context and premise addresses.
[SiteProgram](TimeTravelZF/SiteProgram.lean) scans a lowered tree address.
It recovers the exact preorder table, the budget and the counter for the
right premise of a cut. [TreeSchedule](TimeTravelZF/TreeSchedule.lean)
initializes the control and supplies this table to the block program.

How is the lowered address produced? [LowerProgram](TimeTravelZF/LowerProgram.lean)
traverses the original tree address. At an instantiation it extracts the
instance from the first formula in the premise context. At a split it constructs
two cuts and their terminal branch. The theorem `eval_lowerCode` verifies
the entire output address, including every new context.

[SlotProgram](TimeTravelZF/SlotProgram.lean) implements first-match selection
by formula code. [FrameProgram](TimeTravelZF/FrameProgram.lean) evaluates
arithmetic terms under the saved numerical bindings.
[TerminalProgram](TimeTravelZF/TerminalProgram.lean) verifies the emitted
trip, output control and board for successful logical clashes, splits and
both kinds of instantiation.

How can the next draw locate the retained seed? A draw of size k
adds 2k slots and keeps the seed fixed. A trip increases the width and
the seed index by the same amount. [RetainedProgram](TimeTravelZF/RetainedProgram.lean)
therefore subtracts two initial slots and all draw contributions from
the current width. [LogicalProgram](TimeTravelZF/LogicalProgram.lean)
uses that index for structural moves and cuts. Its `logical_block`
theorem verifies the batch and next control for the whole logical route.
[GraphProgram](TimeTravelZF/GraphProgram.lean) verifies the same output
for all seven graph rules. A relay passes the original evidence unchanged.

[ArithmeticLeafProgram](TimeTravelZF/ArithmeticLeafProgram.lean) constructs
the target formula under a fresh number binder and evaluates the witness
in the original environment. [RowProgram](TimeTravelZF/RowProgram.lean)
selects the suffix of the saved chain that begins at a smaller row witness.
Both parts of the reply use that same suffix.

[DirectProgram](TimeTravelZF/DirectProgram.lean) combines the four direct
routes. The theorem `direct_block` verifies their output for every successful
direct block satisfying the state invariant, independently of the deferred
handler. The deferred blocks are verified below.

When a return follows a batch of draws, [AfterProgram](TimeTravelZF/AfterProgram.lean)
executes those draws before reading the marker and appends the resulting
trip to the batch. [BankProgram](TimeTravelZF/BankProgram.lean) checks
the common roof, bank creation and supply instructions, including the
reverse birth order of the supporting chain.
[DeferredProgram](TimeTravelZF/DeferredProgram.lean) integrates these
instructions.

Which evidence moves on a return? [SpecialProgram](TimeTravelZF/SpecialProgram.lean)
opens a seal with the actual marker width. [BackProgram](TimeTravelZF/BackProgram.lean)
computes the retained seed after the first trip. Collection then moves the
denial a second time while preserving the witness on the restored page.
[TriggerProgram](TimeTravelZF/TriggerProgram.lean) also checks the saved
minimum response, including the two different dependency indices.
[ReturnProgram](TimeTravelZF/ReturnProgram.lean) reduces execution to
the four initial instructions for insertion, collection, regularity and
minimum, plus the return to regularity.
[RegularDispatch](TimeTravelZF/RegularDispatch.lean) discharges both
regularity cases, including the variable padding and the resulting roof
positions. [MinimumStackProgram](TimeTravelZF/MinimumStackProgram.lean)
constructs the minimum stack. [ReplayRecurrences](TimeTravelZF/ReplayRecurrences.lean)
gives open PRA deductions for stack, padding and trail recursion.
[MinimumDispatch](TimeTravelZF/MinimumDispatch.lean) leaves the insertion
and collection starts. Minimum instructions cache the two formula keys
alongside the original operands. Computing those keys from the source is
an outstanding compiler obligation. [MinimumEquations](TimeTravelZF/MinimumEquations.lean)
proves the encoder and input composition equations in PRA.
[TriggerRecordProgram](TimeTravelZF/TriggerRecordProgram.lean) constructs the
denials saved by insertion and collection and proves that the retained
base remains fixed throughout the preparatory draws.

How does the program recover the denial of the right formula?
[TriggerKeys](TimeTravelZF/TriggerKeys.lean) preserves the first free
index for insertion. For collection it interchanges the first two and
leaves room for the collecting set. [TriggerPlan](TimeTravelZF/TriggerPlan.lean)
uses that formula to select evidence and uses the original archive length
to identify the birth record. [FullDispatch](TimeTravelZF/FullDispatch.lean)
proves `executes` for the concrete numerical program on every successful
block satisfying the replay invariant. All 33 instructions and all
special returns are covered.

What follows already from this program? In
[AddressStrategy](TimeTravelZF/AddressStrategy.lean), `addressMoves` is
a fixed primitive recursive program. Its parameter is the original
contextualized auxiliary tree address. For every tree checked at the empty
sequent, `address_prefix` proves legality of each prefix at the computed
budget. Consequently `consistency_of_address_stop` derives the truth of
ZF consistency in the standard model from the truth of a single stopping
instance. This argument uses the Lean translation to supply the address.
The requested internal PRA deduction still needs the numerical compiler
from the script code and a proof of preservation inside PRA.

[SourceFormula](TimeTravelZF/SourceFormula.lean) computes the translation
of each ZF formula and context, substituting both atomic arguments in
one pass. [SourceLogical](TimeTravelZF/SourceLogical.lean) constructs
the addresses of seven logical rules given their premise addresses.
[SourceFresh](TimeTravelZF/SourceFresh.lean) handles fresh variables
by reading the lifted context from the premise.
[SourceTrace](TimeTravelZF/SourceTrace.lean) records each frame visited
by the numerical ZF script checker. On a successful run the newest
frames are ready to be read first, with children before their parent.
[SourceAssembly](TimeTravelZF/SourceAssembly.lean) proves by induction
on the fuel that processing this list leaves the premise addresses in
the required order. [AssemblyProgram](TimeTravelZF/AssemblyProgram.lean)
implements the second pass by primitive recursion.
[ScriptStrategy](TimeTravelZF/ScriptStrategy.lean) reduces the numerical
script-to-move theorem to the local address construction condition
`Assembles`.

[SourceStack](TimeTravelZF/SourceStack.lean) and
[SourceActions](TimeTravelZF/SourceActions.lean) implement the
eleven source tags, with three subprograms for nonlogical leaves.
[SourceInduction](TimeTravelZF/SourceInduction.lean) proves equality to
the interpreter's address when those subprograms supply its exact leaves.

Can the compiler reuse a single proof at different depths?
[ClosedLeaves](TimeTravelZF/ClosedLeaves.lean) proves that increasing
the available variables preserves checking. A weakening therefore
imports a fixed closed proof at any use site. The reflexivity program
cuts against a fixed proof excluding a non-reflexive object and
instantiates the opposite branch at the supplied index.
[FixedAddress](TimeTravelZF/FixedAddress.lean) builds constants from
syntax constructors. [SourceAxioms](TimeTravelZF/SourceAxioms.lean)
handles the seven fixed ZF axioms this way.

Sharing replaces some derivations with different checked trees.
[CheckedAssembly](TimeTravelZF/CheckedAssembly.lean) verifies the tree
actually produced. Its theorem `compiler_prefix` now requires programs
for equality substitution and the two variable axiom schemas. It is a
Lean evaluation theorem. The internal PRA deduction remains open.

[EqualitySubstitution](TimeTravelZF/EqualitySubstitution.lean) discharges
the first of these three requirements. The proof compares two instances
of a formula, swapping them under negation and raising both distinguished
indices under a binder. [MatrixTable](TimeTravelZF/MatrixTable.lean)
proves that even the swapped lookup precedes its parent. At an atom the
program instantiates closed symmetry and congruence proofs, allowing
repeated indices. [MatrixEvaluation](TimeTravelZF/MatrixEvaluation.lean)
checks the resulting tree. The specialized theorem `schema_prefix`
requires only the Separation and Replacement builders.

[SchemaClosure](TimeTravelZF/SchemaClosure.lean) checks one uniform
recursion for arbitrarily many parameters, including zero. Each step
removes one slot from the depth and introduces a universal quantifier.
[SchemaAssembly](TimeTravelZF/SchemaAssembly.lean) weakens the resulting
closed tree into the actual context. [SchemaInstances](TimeTravelZF/SchemaInstances.lean)
also handles the quantified base set. The theorem `base_prefix` assumes
a numerical proof for each inner schema at depth k+1, with just the
denial of that inner formula in the context.

[SeparationSkeleton](TimeTravelZF/SeparationSkeleton.lean) checks that
a fixed raw Separation proof uses no equality rules. This permits each
equality atom to stand for the varying predicate at its first argument.
[SkeletonCheck](TimeTravelZF/SkeletonCheck.lean) proves that this
substitution preserves the checker, including insertion under the roof.
[SkeletonAddress](TimeTravelZF/SkeletonAddress.lean) computes the address
of the resulting tree. [SelectionWitness](TimeTravelZF/SelectionWitness.lean)
opens the denied interpreted existential at the raw witness. Its remaining
assumption `CompareOK` concerns the two membership laws at that witness.

[FamilyRules](TimeTravelZF/FamilyRules.lean) builds a numerical program
together with its evaluation proof for each logical rule.
[SelectionDirections](TimeTravelZF/SelectionDirections.lean) transfers
the predicate between representatives in both directions while preserving
the parameter slots. [SeparationProgram](TimeTravelZF/SeparationProgram.lean)
combines the implications at one fresh object. Its `separation_ok` verifies
the entire schema. The compiler theorem `replacement_prefix` now requires
only the inner Replacement proof program.

[ImageCollection](TimeTravelZF/ImageCollection.lean) selects the
collection set before any input is supplied. [ImageFilter](TimeTravelZF/ImageFilter.lean)
uses the verified Separation program with one additional parameter.
[ImageComparison](TimeTravelZF/ImageComparison.lean) reduces equality
of the two specifications to showing that every output belongs to
the collection set under the translated functionality hypothesis.

[ImageInput](TimeTravelZF/ImageInput.lean) changes the input representative
while fixing the output. [ImageLookup](TimeTravelZF/ImageLookup.lean)
finds a representative in the collection. [ImageUniqueness](TimeTravelZF/ImageUniqueness.lean)
identifies both outputs via the same distinguished output.
[SourceStrategy](TimeTravelZF/SourceStrategy.lean) assembles the two
schemas and the remaining source rules. For every accepted ZF refutation
code p, `source_positive` gives a positive numerical budget and
`source_prefix` checks the legality of every finite history produced by
the fixed primitive recursive strategy with parameter p. The only
hypothesis of `consistency_of_source_stop` is truth of its single stopping
instance. These are standard-model results. Producing PRA deductions
of the frame assertions remains a separate task.

[EmptyReplay](TimeTravelZF/EmptyReplay.lean) proves legality of the
empty history in PRA with arbitrary terms for the budget predecessor
and proof parameter. [FrameEquations](TimeTravelZF/FrameEquations.lean)
exposes the packed stage and the actual history in the invariant.
[FrameProof](TimeTravelZF/FrameProof.lean) produces the induction and
stopping deductions conditional on `Driver.Local`. This still requires
a concrete certificate test, an initial certificate deduction, a
preservation deduction and a deduction that replay on the extended
history returns the successor of a specified state term.

[TableWalk](TimeTravelZF/TableWalk.lean) proves by PRA induction that
discarding k table entries implements truncated subtraction on the
table length. [TableIndex](TimeTravelZF/TableIndex.lean) recovers the
parent index by an explicit difference calculation. [ReplayNode](TimeTravelZF/ReplayNode.lean)
reduces replay of an extended history to one move from the previous
saved state. The two square decoder equations are explicit hypotheses
of this deduction via `Fields`.

[RootInterval](TimeTravelZF/RootInterval.lean) proves the bounded
square-root search correct on an interval by quantifier-free induction.
[CoordinateCases](TimeTravelZF/CoordinateCases.lean) proves a comparison
with explicit differences. [PairDeductions](TimeTravelZF/PairDeductions.lean)
discharges both projection hypotheses. Its `replayNext` is an open PRA
deduction for arbitrary history, move and budget terms. The full source
prefix and consistency deductions still require `OneMove` for a concrete
certificate test.

For a tape to pass the reconstruction check, reading its moves in chronological
order and rebuilding the tape must recover the original code. The empty tape
passes, and adding a move preserves this property. In open PRA, `batchExtension`
proves that appending a batch that passes the check adds its length, preserves
earlier prefixes and agrees with direct board execution. `prefixSuccess` proves
that a successful replay of a checked tape succeeds at every index up to its
length. Applying these deductions to the source strategy still requires a
proof that the emitted batches pass the check and execute successfully.

`PackedSchedule` derives the packed initializer and update equations in PRA.
`ScheduleFrame` uses those equations to track the actual history at index
`i` inside a tape that can already contain more than `i` moves. Its
`scheduledSuccess` deduction recovers a board witness for the scheduled
move from success of the entire block. The conditional `batchPrefixes` and
`batchConsistency` constructions require a source certificate whose test
recovers this tape invariant and whose emitter produces a checked, nonempty,
successful batch at every stage.

`TapeTest` implements all four tape checks by primitive recursion. The open
PRA deductions in `testRules` establish introduction and elimination of this
test together with an extra check. `SourceTest` specializes the extra check to
a program on the proof code, index and packed stage. Its `annotatedPrefixes`
and `annotatedConsistency` still require the source annotation program and
its initialization and block deductions (`Driver.AnnotationProof`).

For both `refuteZF` and `checkZF`, open PRA deductions now recover the
successful final checker state and exclude failure at every earlier index.
`ScriptLog` identifies the state component of the compiler's logging run
with the checker run. `ScriptVisit` shows that each active step logs the
same frame that it expands, while idle steps leave both components alone.
The source trace passes the reconstruction test. It remains to prove that
the reverse traversal builds certified executable code for these frames.

`ReverseAlignment` proves the numerical correspondence for that traversal
in PRA. For a forward index `j ≤ p`, run the real compiler pass for the
difference of the log lengths at `p` and `j`. Its unprocessed log is exactly
the one at `j`. The accumulator starts empty, stays unchanged on idle steps
and applies the compiler's combining program on active steps. At index zero
its top is the compiler output. This accounts for the order of operations.
Certification of the addresses produced by each rule remains open.

`ReverseInduction` allows a second combining program to retain information
erased by the executable compiler. The two stacks advance on exactly the
same frames. For either ZF checker, a PRA induction reduces certification of
the assembled stacks to an empty case and a single active rule deduction.
These obligations (`Script.Certification.Rules`) are explicit hypotheses.

`PairRange.allPairs` proves inside PRA that re-encoding the two projections
recovers every number. As a result every nonzero cell has a head and tail.
`Script.Certification.nodeRules` reduces the local reverse proof to a rule
with explicit frame and tail terms. Scope and typing still require checks.

`StackScan` checks three stacks together. Its PRA deductions require a
compiled address and a witness for each frame and reject leftover entries.
`FrameScope` guards only the individual row test by the scope of the frame's
context. `StackRoot` eliminates the guard at the empty contradiction context.
The root result assumes a proof of the local translation of each active
rule. The specified-formula version additionally needs scope of the denial.

`NegationScope` discharges that additional premise. The PRA lookup proof
for the arity program gives the same bound before and after negation.
`checkedFormulaRow` obtains the singleton denial's scope directly from
`checkZF` acceptance, leaving the same local translation obligation.

`TagDispatch` and `DispatchRules` reduce every successful rule dispatch
to a tag below eleven. `CheckerStacks` and `BranchStacks` verify the
premise counts of all eleven branches and the binary operand order in
the executable compiler. `BranchRows` therefore reduces the two root
proofs to a witness program with the same premise counts and a proof of
the individual scoped row for each tag. Those row proofs remain open.

`AddressFormula` derives the exact address operands for every tag and
proves that changing the stack below the premises leaves the result
unchanged. `WitnessStack` supplies a parallel compiler whose constructors
receive the source frame and ordered child certificates. Its stack arities
are verified. `Internal.Script.Scan.rootCertificate` requires the specific
certificate constructors, the address test and their local proofs.

`ArithmeticLeaves` extracts the three kinds of arithmetic leaves whose
derivations are erased by the instruction encoding. Lowering preserves
membership in this list, including the context of each leaf. The fixed
library covers the seven fixed ZF axioms and the diagonal proof.
`StockDeductions` gives PRA introduction and elimination for lookup by
instruction and context.

The source library also includes fixed helpers for symmetry, congruence,
membership and equality. `SourceCoverage` proves in Lean that this one
finite library covers every arithmetic leaf of the lowered source compiler
output, including the variable Separation and Replacement schemas.
`sourceAvailable` concerns evaluation on natural numbers. The open PRA
proof for generated code and integration into runtime checking remain open.

The arithmetic leaf recognizer checks the whole address. PRA proves
acceptance of a quoted library entry for every pair of inputs and
eliminates an arbitrary accepted address by exact equality with a
library leaf. The Lean theorem `sourceDeductions` supplies a closed PRA
deduction of recognition for each arithmetic leaf in the lowered output.
Uniform construction of the entire replay proof remains open.

The bottom-up address scan reads both child results from a single
course-of-values table. PRA proves its equations on zero and every
nonempty cell, including repeated and missing children.

Every accepted number reconstructs as a complete proof cell. An
alternative rule accepts exactly when at least one of its two tests
returns one. Each alternative sees the child results of the same scan.

The scan checks the requested context at entry. Its arithmetic branch
recovers both the exact leaf address and the requested context. For
every other rule program the lowered source compiler supplies arithmetic
leaves with closed PRA proofs of acceptance in that combined scan.
The other rules still require their own introduction and replay proofs.

The structural cut test reconstructs the entire cut cell and checks
both child results with the asserted and negated contexts respectively.
The proof for source branch 10 uses the actual stack compiler. It assumes
the two translated child judgments. Width bounds are separate.

For the structural test, source rules 0 and 10 now discharge the full
constructor interface. A quantifier-free induction proves that applying
any unary program to a context preserves membership. The actual ZF
renderer commutes with negation. The cut proof obtains the two scoped
premises from the input stack, including the guarded negative premise.
The structural test alone does not certify widths or replay.

The normalized row test checks the result of the actual lowering program
while leaving source addresses on the stack. Rules 0, 9 and 10 have
structural proofs for this test. Double negation lowers to cut and clash.
Given proofs for all eleven rows, the two root deductions yield the
normalized compiler address at the empty context for a refutation, or
the singleton denial of the rendered conclusion for a general proof.
Rule 5 also has a normalized structural proof. The source arity
calculation supplies the scope of both conjuncts. Rendering commutes
with conjunction, and the child receives both formulas in order.
Rule 6 lowers the negative conjunction to two cuts, a terminal pair of
clashes and an explicit weakening that removes the second hypothesis.
These five rows share one scan, extended below with rule 7.
Width and replay remain open.

PRA proves the scope bound for existential bodies and the renderer
equation for existential formulas. The renaming table uses an index
pair of formula code and remaining allowance. The checked recurrences
retain the allowance at conjunction and negation and decrease it at
binders. A quantifier-free descent proof supports changing request
parameters. It now gives the formula-lifting scope theorem in PRA.
Context lifting preserves scope as well. The two guarded child rows for
rules 4 and 7 are available under the actual source checker assumptions.

[TemplateRender](TimeTravelZF/TemplateRender.lean) checks the two quotient
templates with arbitrary input terms, including coincident indices. Under a
binder, slot zero is fixed and both supplied indices shift by one.
[RenderedAction](TimeTravelZF/RenderedAction.lean) checks the target program
on the image of the translation and on tag 4 bank atoms.
[RenderSync](TimeTravelZF/RenderSync.lean) proves the local PRA equations
for all five source constructors. Source and target tables have independent
allowances. Subtracting the remaining allowance from its initial value
gives the same binder depth on both sides.

[CommuteDescent](TimeTravelZF/CommuteDescent.lean) proves in PRA that
translation commutes with renaming for arbitrary scoped numerical formulas.
If the comparison fails, a conjunction passes the failure to its left child
when that comparison fails and otherwise to its right child. The source
formula code strictly decreases. The same argument at the other constructors
and the two checked atom equations exclude any failed request.
[CommuteContext](TimeTravelZF/CommuteContext.lean) extends lifting to
scoped contexts by descent through their tails.
[WitnessRow](TimeTravelZF/WitnessRow.lean) uses this equation to check
rule 7. The witness body becomes the first hypothesis and the other
hypotheses shift together. The remaining rows in `TreeScan.AfterWitness`
are 1, 2, 3, 4 and 8.

[LowerContext](TimeTravelZF/LowerContext.lean) checks that every branch of
lowering preserves the decoded context, even at input zero. This lets the
compiler read the premise context before lowering in rule 4.
[FreshCell](TimeTravelZF/FreshCell.lean) verifies the resulting cut and
the invariance of the closed bank-existence formula under lifting.
[FreshTests](TimeTravelZF/FreshTests.lean) checks both directions of the
weakening and bank-existence tests. [FreshRow](TimeTravelZF/FreshRow.lean)
combines these with the witness and cut rules. Seven source constructors
now share a scan. `TreeScan.AfterFresh` requires rows 1, 2, 3 and 8.

[InstScope](TimeTravelZF/InstScope.lean) proves in PRA that substituting
an index below the current width removes one free slot. At binder depth
h the guard checks that h plus the supplied index is below the local
target width. Both sides increase by one at the next binder.
[InstFrames](TimeTravelZF/InstFrames.lean) extracts the initial bound from
the source checker and checks the translated premise.
[InstanceRow](TimeTravelZF/InstanceRow.lean) verifies rule 8 by cutting
on the instance read from the premise and closing the other branch by a
clash after instantiation. Eight source constructors now share the scan.
`TreeScan.AfterInstance` requires reflexivity, substitution and the axiom row.

[ClosedUse](TimeTravelZF/ClosedUse.lean) checks the exact weakening cell
for a fixed proof checked at depth zero. It requires the proof's singleton
assumption in the current context and compares the entire lowered child
address. [QuoteDiagonal](TimeTravelZF/QuoteDiagonal.lean) verifies that
instantiating the quoted diagonal at i gives the rendered negative equality
at i. [ReflexivityRow](TimeTravelZF/ReflexivityRow.lean) assembles the
cut with that fixed proof and the instance and clash branches of rule 1.
Nine structural rows now share the scan. Equality substitution and the
axiom row remain. The game driver can enter a fixed proof at descendants.
Replay must justify these steps even when the structural scan recognizes
the entire address at its root.

[AxiomTags](TimeTravelZF/AxiomTags.lean) checks the nine-way axiom
selection on numerical inputs. A nonzero output forces a valid tag.
[AxiomDispatch](TimeTravelZF/AxiomDispatch.lean) checks the compiler's
corresponding selection. The seven fixed cases use their checked singleton
proofs, including Power Set and Infinity. For Separation and Replacement,
[AxiomSchemaInputs](TimeTravelZF/AxiomSchemaInputs.lean) obtains the body
scope from the declared parameter count and the axiom check.
[AxiomRows](TimeTravelZF/AxiomRows.lean) reduces the remaining structural
scan obligations to equality substitution and the two uniform schema
proof builders. The assembly theorem is conditional on these three inputs.

[CloseBinder](TimeTravelZF/CloseBinder.lean) verifies the two weakenings,
witness step and double negation that close one parameter.
[CloseInduction](TimeTravelZF/CloseInduction.lean) constructs a PRA
induction for the compiler loop. After i steps, for i at most k, the
formula has i universal quantifiers added and fits at width k minus i.
The second component proves the singleton denial of that formula.
[CloseFamily](TimeTravelZF/CloseFamily.lean) handles the extra binder for
the base set and the final weakening for both actual schema programs.
The remaining schema obligations are the two inner formulas' scope and
their singleton proof addresses at width k plus one.

[RaiseScope](TimeTravelZF/RaiseScope.lean) generalizes the scope argument
for lifting. If a renaming increases each free index by at most m, the
renamed formula fits at the original width plus m. Under any binder depth,
bound slots stay fixed and free slots satisfy the same increase bound.
[RaiseTemplates](TimeTravelZF/RaiseTemplates.lean) checks the inner
Separation and Replacement formulas, including the distinct maps for the
witness, competitor and output. [RaiseBases](TimeTravelZF/RaiseBases.lean)
leaves only the two singleton deductions for the schema part of the scan.
Equality substitution remains a separate input.

The source checker now supplies the slot bounds, body scope and three
hypotheses for substitution. The weakening check reads the child's actual
context and checks each of its three entries in the parent. Compare.assemble
reduces structural checking to the two schema bases and a deduction for the
two instances of one formula. That last matrix deduction is still required.

The PRA equations for all five matrix branches now identify the actual
recursive calls. The launch uses the paired input code as its allowance.
Each parent pair bounds both coordinate squares. A child pair lies below
the next square of its larger coordinate, even when negation exchanges
the children. This supplies the strict table bounds. At a binder, reducing
the allowance advances both distinguished indices. The atomic branches
receive the two bodies and the exact three-entry context. The equations
leave the validity of the returned deductions open.

For negation and conjunction the result now follows from validity at
the requested children. Negation imports the reversed child under the
positive second body. Conjunction unpacks the first formula and weakens
each child under its own denial. Both steps derive the allowance bounds
for the child requests. The binder has its new bounds and indices, with
the deduction itself still to check.

The existential step now follows from its child deduction. Why does
opening the lifted denial at zero give the required body, even beneath
more binders? At depth h the first traversal lifts at h+1 and the second
instantiates at h. Slots below h stay fixed, slot h returns to h, and
each higher slot advances and then retreats. Reopen.uniform checks this
by descending on the original formula. Both depths advance together
under a binder. Compare.reopen transports this identity to the rendered
body. Compare.binderStep uses it with the exact lifted context in the
witness and instantiation instructions. The atomic deductions and
uniform matrix descent remain open.

The atomic program must justify its first coordinate in reverse and
its second coordinate forward. Orient.searchEq proves that the search
in the compiler agrees with context membership on arbitrary coded lists.
The orientation proof checks the equal and direct-hit cases, and uses
the symmetry deduction on a miss. Compare.atomStep reduces the two
atomic branches to Orient.Rules, which still needs the symmetry and
directed congruence deductions. The scope bounds for later replay are
separate from these structural address checks.

Clauses.rules now supplies both missing deductions. A fixed formula
can receive arbitrary numerical slots. When a binder is opened, the
new value takes slot zero and the previous slots return to their old
indices. This gives the compiler's two arguments for symmetry and
four arguments for congruence in outermost-first order. After all
openings, each denial splits into clashes with the retained assumptions.
The three closed proofs use the same address check as the diagonal book.
All five matrix cases now have structural proofs. Uniform descent on
a variable formula and replay inside the books remain separate tasks.

The three uses of comparison share a slot property. Their two maps
agree at every positive index. At zero they either coincide or select
the designated equality in one of its two directions. Align.coord
proves that bound variables stay fixed and the same alternatives hold
on free variables after shifting both designated indices. Align.testEq,
Align.intro and Align.elim implement the finite test for that property.
The two program heads are kept distinct for the schema comparisons.

Match.uniform supplies the PRA descent for a variable formula. A request
records two renaming environments and the order in which the matrix
needs their results. Negation changes that order. Conjunction selects a
failing child by checking the left result first. Under a binder both
allowances decrease and the two scope bounds increase. In each case
the original formula code decreases. The guard checks only the ordered
pair needed at the current request.

Match.compare launches the proof on two renamings. Match.instances
specializes it to substitution, including repeated indices. Match.assemble
now requires only the two schema base deductions for the structural scan.
This still leaves replay and arithmetic reflection open.

The family programs rename the translated formula before embedding it.
The comparison program renames the original formula first. Pure.renameFormula
proves that the two orders agree, using the pure formula tags on both
sides and checking the atomic templates under their own binders.
Transfer.transfer and Transfer.changeInput now verify the comparison
calls with the hypotheses written by the Separation and Replacement
families. Their surrounding contexts and the rest of the schema
deductions remain to be checked.

[FusionDescent](TimeTravelZF/FusionDescent.lean) constructs PRA deductions
composing two source renamings on a scoped formula from a proof of their
action on individual slots. The second traversal may start under extra
binders. [FusionSelection](TimeTravelZF/FusionSelection.lean) applies this
to lifting, opening and composing the selections used by Separation.

[FusionMatrices](TimeTravelZF/FusionMatrices.lean) checks that the rendered
source matrices agree with the family programs at the initial slots for
Separation and Replacement. The remaining context checks include the
changes of slots inside the respective witness proofs.

[WitnessContexts](TimeTravelZF/WitnessContexts.lean) verifies the three
Separation context lifts and the opening of the raw law at zero. The
matrix can sit below a binder with an allowance inherited from the entire
formula. [WitnessChallenge](TimeTravelZF/WitnessChallenge.lean) checks
the witness and split given both branch deductions, and checks the raw
opening given its child deduction and the law in the current context.

[WitnessReverse](TimeTravelZF/WitnessReverse.lean) now combines both
checked branches into a PRA deduction for the actual comparison program
`Source.Family.comparisonOut.p`. Its inputs are the source scope proof and
the equation identifying the first input with the matrix. Both directions
use the same checker with finite context inclusion tests up to length ten.
The two fixed membership trees are checked by instantiation, split,
weakening and clash. The outer witness bridge and raw Separation axiom
still have to supply the context for this comparison.

[SeparateBase](TimeTravelZF/SeparateBase.lean) checks the outer witness
bridge given the raw proof. Its proof extracts the raw law, lifts both
existentials and reopens the interpreted denial at the new slot.
[SeparateInsert](TimeTravelZF/SeparateInsert.lean) identifies the insertion
trigger with the filled formula in the raw proof. The auxiliary renamer
handles both coordinates of precedence and the single coordinate of a
roof. [SeparateFragment](TimeTravelZF/SeparateFragment.lean) verifies
lifting and instantiation for the formulas used in this skeleton.

[SeparateComplete](TimeTravelZF/SeparateComplete.lean) discharges the
Separation field of `Raise.Proofs` for the structural scan. It checks the
actual raw skeleton with formula holes, including transitivity, edge,
common roof and insertion leaves. All context restrictions on this fixed
tree pass the explicit length and fragment test. The scan checks the
leaf instruction and the required formulas in the context. Depth bounds
for replay remain a separate obligation. The two root deductions now
take the Replacement base deduction as their only missing constructor.

[ReplaceStart](TimeTravelZF/ReplaceStart.lean) checks the initial
Replacement steps given a checked continuation in the third context.
Collection swaps the two distinguished variables and skips the source
set. The filter reuses the Separation deduction at one more parameter.
Its defining predicate fits even when the original relation has no extra
parameters.

[Comparison](TimeTravelZF/ReplaceCompare.lean) now checks the two possible
directions of disagreement with the filtered set. The surviving branch
keeps an output together with its denied membership in the collecting set.
[Input transfer](TimeTravelZF/ReplaceInput.lean) changes the input to a raw
representative while keeping the output at slot two and the parameters
starting at slot six.

[Lookup](TimeTravelZF/ReplaceLookup.lean) opens the collection bound at
the raw input. The proposed output contradicts the empty fibre case.
[Membership](TimeTravelZF/ReplaceHit.lean) checks the compiler's quoted
witness deduction. If the collected output represents the proposed one,
its membership contradicts the denial. The remaining branch retains both
relation instances and their denied equality for the uniqueness deduction.

[Uniqueness](TimeTravelZF/ReplaceIdentify.lean) applies the same law at
slots four and one. Both outputs represent the distinguished output.
The saved equality deduction then contradicts their denied equivalence.
[Saved proofs](TimeTravelZF/ReplaceStock.lean) checks the exact lowered
child and all the assumptions of each of the two fixed deductions.

[ReplaceComplete](TimeTravelZF/ReplaceComplete.lean) supplies the last
constructor. All eleven source rules now use a single structural checker
with its extension slot set to zero. Given a PRA deduction that the
numerical ZF checker accepts a proof, the construction produces a PRA
deduction of structural acceptance at the compiled root. This works for
refutations and for proofs with a specified conclusion. Replay still
requires the width and execution invariants for the reachable instructions.

[Total lookups](TimeTravelZF/TotalBound.lean) bound every object read by
the maximum of the stored representatives and zero. This makes the default
coordinate explicit even when the list is empty. [Frame updates](TimeTravelZF/TotalFrame.lean)
preserve this bound when a new representative is in range. The numerical
[return deduction](TimeTravelZF/TotalCall.lean) keeps the frame and
dependencies frozen, reads the marker width at the shifted endpoint and
shifts the incoming evidence by that width. These PRA equations still
need a proof of the legality of the return.

[Trip execution](TimeTravelZF/TripGuards.lean) gives a PRA deduction of
the precise pasted state from successful lookups, companion tests, credit
bounds and a graph equality. [Saved returns](TimeTravelZF/TripReturn.lean)
specialize the deduction to the single move emitted by the actual call
program. The return shares the repeated pair of lookups. The restored
frame and dependencies stay fixed while the incoming evidence shifts by
the marker width. Establishing these guards on every reachable call remains
open.

[Saved histories](TimeTravelZF/TripMarker.lean) use the ordered history of
the live key. Appending the key to this history puts it at the last slot.
The companion test compares sets, so the proof also checks equality with
the list obtained by prepending the key. Both facts hold with repetitions.
[Transport](TimeTravelZF/TripPaste.lean) locates each copied dot in the
actual pasted board. [Return after a trip](TimeTravelZF/TripReserve.lean)
preserves both live histories and the archived pivot when the intervening
trip has enough credit. It derives the shifted return given a positive
reserve and reflexivity at the new key. The proof still needs that graph
fact and the initial construction of the reserve.

[Graph reflexivity](TimeTravelZF/GraphReflexive.lean) now supplies the
graph fact. The numerical grid lists every in-range pair. Filtering keeps
each diagonal pair and each subsequent closure round retains it.
[Shifted calls](TimeTravelZF/GraphPosition.lean) derive the position
bound from the old key lookup, so the saved return after a trip requires
only the reserve and credit bounds. The initial reserve remains to be built.

The next step constructs that reserve. Given a legal base and ceiling
witness with the required permission, a draw of length k+2 creates
a key and marker in its last two roof births. The second birth saves
the first roof at full credit. For positive starting credit,
`Travel.Birth.runSequence` proves in PRA that the draw followed by
the emitted call succeeds and restores the supplied frame with the
argument and key. It assumes the draw conditions at the input board.
Preservation across intervening moves and the general compiler
execution invariant remain open.

An earlier reserve survives both phases of any draw. The PRA induction
for `Travel.Birth.Growth` preserves each successful point and archive
lookup and gives the exact new width (old width + k) + k. The last
roof of a positive draw supplies the diagonal graph entry for the
old key. Thus `Travel.Birth.continueWith` extends any successful
prefix by a permitted positive draw and the saved call, provided the
reserve has positive credit. The argument shift uses the original
marker history. The scheduler still has to supply these premises.

For consecutive draws, `Travel.Birth.chain` derives the second draw
check from the initial position. The first draw creates two final roofs.
The next base must already be in bounds before the first draw.
Saturation preserves each bounded edge by taking that same edge as
the witness in the arrow search. This preserves a required pin edge
through both loops. The last roof gives every old point a ceiling.
`Clearance` records the budget and pin evidence for the second draw,
including the case of a reset to one. The theorem verifies both draws
and the call emitted for the first pair of roofs. Producing such
evidence throughout the compiler execution remains open.

The ordinary logical draws use the compiler's `retainedBase` program.
`Travel.Anchor.track` relates its value to the board width, the sum
of draw lengths counted twice, and a surviving edge to the adjacent
roof. The PRA proofs establish this formula at `seedCode` and preserve
it through both move types. A trip shifts both endpoints by the
restored width. The formula `valid` adds successful execution of the
entire tape from the seed. Given this formula, at least two budget
units and the opcode equation, `cutStep` and `structuralStep` prove
the actual packed update for `Numeric.advance logicalCode` and
preserve `valid`. The other selector branch reduces to `terminalCode`.
The control typing, budget supply and terminal execution still require
the compiler invariant.

For terminal opcodes 0, 4, 7 and 9 the PRA proofs now evaluate the
arguments and prove the packed scheduler update given a selected
denial and its return evidence. The lookup is first-match, so an
added occurrence shadows an older one. The saved cut page has the
decremented budget and the original pin. A later trip to that page
restores those controls.

`Travel.Exit.cutClash` checks two consecutive logical updates. It
starts with a valid tape, at least two budget units, positive initial
credit, an old positive input at the selected slot and a table row
for the left child. The right child is a clash on the cut formula.
The proof derives the new denial, its return guards and the restored
left control, and proves validity of the extended tape. The general
case still requires typed evidence across arbitrary intervening
instructions, including special dispatch.

The next proofs connect logical updates to the actual source scheduler.
`Travel.Reindex.checkedStart` pairs the accepted root with the initial
packed stage. For a formula occurring in a requested context, the
first-match search returns an occurrence, and the selection map copies
the original chosen evidence there. The four structural controls have
explicit frame and input equations. For a stage that appends one move,
`Synced.forward` derives nonempty successful emission and carries
the replay history and its PRA legality proof to the next stage.
`Synced.three` applies this to a cut, a context selection and a clash.
It needs a synchronized starting stage, three budget units, both
requested formulas, the original positive slot and the left table row.
The result includes the restored continuation. This does not yet
construct a uniform invariant for arbitrary runs.

`Travel.Multi.sync` connects an arbitrary nonempty emitted block to a
single scheduler stage. It requires the block execution, the extended
tape equation and the retained point invariant on the output. The
history proof uses only the prefix read by that stage. For the common
roof and bank instructions the program emits one or two draws followed
by a return. The bank's second draw uses a newly born point. The
last roof of the first draw supplies its ceiling.

`Travel.Multi.freshRun` checks the generated bank cut, its bank leaf,
the restored object witness and the following context selection.
Starting from a synchronized stage it requires four budget units
and the left table entry. It derives the saved return and executes
six moves over four stages. The three bank coordinates and the
witness are shifted by the saved marker width. The proof still
needs a general table placement and evidence typing argument.

[Placement](TimeTravelZF/SiteFresh.lean) discharges the lookup premise
of that replay. The current subtree's rows form a prefix of the table
after dropping the program counter. The root starts at zero. A cut
stores its left child at the counter and places the two subtrees
consecutively after that entry. The right offset agrees with the
executable skipLeft program even when the left subtree has no rows.
Travel.Placement.fresh carries the position through all four stages
and leaves it at the continuation. General delayed returns still need
a proof that their saved evidence retains this position.

[Funding](TimeTravelZF/FundReady.lean) keeps two bounds. The current
board covers five plus four times the current subtree height. The
initial budget covers the subtree's maximum cut requirement. The
executable scheduler establishes both at the root. A cut retains
the left position and its bounds on the saved page while execution
continues on the right. [Fresh replay](TimeTravelZF/FundFresh.lean)
now carries both bounds and placement without extra room or lookup
premises. [Returns](TimeTravelZF/FundReturn.lean) restore them for
clash, common and bank instructions given the matching selection and
return or reserve evidence. Proving that the evidence exists for all
reachable calls remains open.

[Saved denials](TimeTravelZF/DenyRecord.lean) use quantifier-free
formulas for a specified occurrence. A cut saves the older dependencies
on its archived page. Restoring the page preserves their slots and
credits. The [incoming argument](TimeTravelZF/DenyTransfer.lean)
moves by the page width and its credit is capped. The caller's grade
pays for each denial inside it. [Selection](TimeTravelZF/DenySelect.lean)
uses the first matching context index for both formula and evidence.
[The nested cut](TimeTravelZF/DenyNested.lean) creates a new denial,
passes the earlier denial through the first return and invokes it on
the resulting board. It assumes the earlier selected occurrence and
a positive input. The uniform proof still needs a numerical invariant
covering all paired context and evidence entries.

[Input checks](TimeTravelZF/CheckRun.lean) scan the context, physical
inputs and annotations together. The lengths must agree. A nonzero
[scan result](TimeTravelZF/CheckWitness.lean) identifies a failing
index plus one. Each [row test](TimeTravelZF/CheckFormula.lean) can
compile a quantifier-free formula into a primitive recursive program
with PRA proofs of both directions. The current instance checks
top-level negations against saved denials. Context restriction uses
the same first match for physical inputs and annotations. A cut adds
an annotation and preserves the older checks. Clash derives the call
from the two membership premises. Its output has a funded, positioned
continuation. Reconstructing the input check for that continuation
requires further evidence about frozen dependencies and the argument.

[Archived environments](TimeTravelZF/ArchiveLists.lean) reuse the row
check on a saved board paired with the current archive. Draws and trips
preserve the frozen checks. On [return](TimeTravelZF/ArchiveReturn.lean)
the incoming argument moves and the frozen list retains its coordinates.
The [ledger](TimeTravelZF/ArchiveGrowth.lean) checks every archived list.
A cut appends its original environment. A [nested callback](TimeTravelZF/ArchiveTwice.lean)
uses an earlier reference after the argument moves and preserves the
ledger and live list checks through both returns.

The incoming reference remains a premise. The ledger currently checks
top-level denials and does not establish recursive typing or the link
between every denial and its source context. Agreement of head tag and
grade suffices to change the formula for this check. Semantic agreement
of closed formulas under the two frames requires a separate proof.

[Linked replay](TimeTravelZF/LinkVerified.lean) discharges the incoming
reference premise for the cut, finite keep and clash fragment. At a cut
the log records the left subtree and its original context. Frozen lists
refer only to older entries. On a clash the same first match selects the
physical denial and its reference. The log supplies a scanner proof for
the restored subtree. Comparing the tags through consecutive negations
allows the new head to retain its own reference after restoration.

These PRA derivations assume the corresponding scanner rule is enabled.
General dispatch, evidence for other connectives and semantic agreement
under the two frames remain open.

[Scanner dispatch](TimeTravelZF/LinkCases.lean) now starts from the
current subtree check. It uses the scanner's exhaustive alternatives to
supply the enabled tests internally. For cut, clash, bounded keep,
singleton keep and fresh keep, it passes the full successor invariant to
a common continuation. The fresh case deletes the two bank hypotheses
using list inclusion. The proof of legality at the next index still
requires the arithmetic cases and the remaining scanner alternatives.

The inserted keep case also follows by deleting the second hypothesis.
[Conjunction projection](TimeTravelZF/LinkProject.lean) proves the
physical draw, child scan and ledger preservation for unpack. Copying
a pair sends each child at the same offset. When the returned pair is
first, unpack selects it even if another occurrence has the same formula.
The physical step alone gives legality at the next index. Repeated use
requires evidence and live references for the enlarged list of inputs.

[Conjunction certificates](TimeTravelZF/LinkCert.lean) record the
formula, physical value, annotation and reference at each node. The
checker recurses into both children of a conjunction and stops at a
denial, where the ledger supplies the reference check. Both child codes
are smaller than the parent. Quantifier-free induction over the checked
codes proves preservation under draws and ledger extension.

[Supported.unpack](TimeTravelZF/LinkCertReplay.lean) selects a certificate
at the same index as the physical input, checks the two projections and
extends all three lists of annotations, references and certificates.
[Cut and restriction](TimeTravelZF/LinkCertCut.lean) preserve this
invariant too. Other positive constructors still need recursive checks.
The clash proof for the earlier invariant does not yet transport these
trees across a return or restore certificates for the frozen context.

[Saved certificates](TimeTravelZF/LinkVaultStore.lean) associate each
cut with its original certificate list at the same ledger index. The
proof checks the list against the saved board and the current archive.
It preserves this check through draws, later cuts and trips. On return
the selected reference recovers the entire frozen list.

[Clash](TimeTravelZF/LinkVaultClash.lean) also restores the new head
when the supplied formula is a non-conjunction or a conjunction with two
non-conjunction children. The shape comparison now records both ordered
child shapes and grades at each conjunction. The caller's grade bounds
each child separately, including a denial carried inside the pair.
Nested conjunctions need a recursive transfer of the incoming certificate.
These checks do not yet establish equality of interpreted formulas.

[Recursive transport](TimeTravelZF/LinkMapInduction.lean) removes the
nesting restriction for conjunction certificates. It indexes the copy by
the pair of the old certificate and the target formula. At a conjunction
both coordinates decrease. The square pairing bound in `Compare.smaller`
therefore justifies both table lookups. Each call uses the original
caller's grade bound. Quantifier-free induction verifies every smaller
request and the new root. The guard stops recursion at a denial.

[Split](TimeTravelZF/LinkVaultJoin.lean) combines two selected certificates
and returns the pair. [Dispatch](TimeTravelZF/LinkVaultCases.lean) carries
the strengthened state through cut, clash, unpack, split and four context
restrictions. The other scanner branches and arithmetic cases are still
premises. Agreement of interpretations under changed frames remains open.

Why check the instance at its parent? Opcode 7 reads the positive
formula there. Its child may close on an unrelated contradiction.
The scanner now tests the lookup, and both compiler paths prove that
test. `Vault.State.issue` identifies the sending certificate and gives
the returned state with the shifted object and recursively sent payload.
`Vault.reopenInstance` checks the receiving lookup even if the same
formula occurs further down the list. Slot zero reads the shifted
object, successor slots read the previous objects, and the numerical
environment is unchanged.

Which body should the receiver find inside the witness? The sender
holds an instance at a specific object index. The receiver needs the
body under a new binding. [Renaming](TimeTravelZF/LinkRenameInduction.lean)
preserves the formula structure and grade by quantifier-free induction
on the pair of the formula and the remaining allowance. This works for
both lifting and instantiation. The comparison follows the body under
every binder, so the saved link supplies the receiving body structure.

[Witness transport](TimeTravelZF/LinkMapWitness.lean) copies the proof
at the left child of the certificate and the whole body of the target
formula. Both indices decrease. The tag-10 check requires that child to
certify the evidence at the right of the physical object pair.
`Vault.State.issue` stores the transported child, and
`Vault.State.recoverWitness` recovers it after a draw.

What happens to earlier assumptions when the witness occupies slot
zero? Their free object indices shift, but their evidence stays in
place. [Retyping](TimeTravelZF/LinkLiftTree.lean) changes the formulas
in a certificate recursively while preserving its evidence, annotation
and saved reference. Each old certificate supplies its own formula.
[The list proof](TimeTravelZF/LinkLiftRows.lean) checks the result at
each in-range position, so duplicate formulas keep their own inputs.
`Vault.State.openWitness` now supplies the whole successor state to
the dispatcher.

What if the machine draws before returning? `Vault.State.receiveAfter`
uses the ledger and saved certificate lists on the board reached by
those draws. [The fresh leaf](TimeTravelZF/LinkVaultBank.lean) performs
two draws and supplies a witness with a bank certificate. [The common
roof](TimeTravelZF/LinkVaultCommon.lean) performs one draw and supplies
a witness with a roof certificate and two ordered path certificates.
The proof checks the nested structure of this evidence. Its interpretation
in the graph is a separate obligation. Arithmetic, equality and other
set-theoretic branches still remain.

[Transitivity and edge](TimeTravelZF/LinkVaultPaths.lean) use the direct
graph dispatcher. Both instructions send a fixed atomic value to the
selected denial. The scanner lemmas retain both path premises for
transitivity and the membership premise for edge. Proving that their
interpretations entail the returned path requires agreement of the
endpoints in the interpreted graph.

[Fixed proof entry](TimeTravelZF/LinkVaultBooks.lean) handles the diagonal,
symmetry, the two congruences, seven axiom proofs and two saved replacement
proofs. A wrapper checks context inclusion and enters the actual lowered
quotation. The [extended scanner](TimeTravelZF/BookScan.lean) accepts an
ordinary checked tree or a live cell equal to an address from the finite
[table of paths](TimeTravelZF/BookPaths.lean), with the requested context
in either case. The same check applies to saved cut sites. This change
affects the replay invariant only. The machine still executes the original
instructions. The dispatcher requires separate deductions for the table
entries, the arithmetic stock, insertion and collection.

The [path reader](TimeTravelZF/BookDispatch.lean) supplies the subtree,
context and both binder depths to the continuation. Lean checks
[normality and proof checking](TimeTravelZF/BookValid.lean) at every listed
occurrence. The [PRA lowering proof](TimeTravelZF/BookCommute.lean)
commutes with quotation for every tree, including both numerical binder
instructions. [Address projection](TimeTravelZF/BookProject.lean) follows
the path in PRA and recovers the exact quotation and context. This
argument uses the constructor programs throughout, avoiding a numeral
for the entire tree.

The [interior dispatcher](TimeTravelZF/LinkVaultBookRoute.lean) now
handles cuts, clashes, context restrictions, conjunction unpacking and
terminal splits. Normality rules out double negation. For a cut the two
path extensions give separate checked addresses. The left certificate is
saved with the return site and the right one becomes active. The remaining
interior continuation covers the other terminal instructions. These
structural deductions still require the separate semantic and global
progress arguments.

The [number transport proof](TimeTravelZF/LinkMapNumber.lean) checks
the evidence child of a numerical witness. Sending preserves its number
and recursively transports the child. The [instance step](TimeTravelZF/LinkVaultNumberIssue.lean)
uses the actual numerical premise. The [opening step](TimeTravelZF/LinkVaultNumberOpen.lean)
extends the number frame and retypes the context in order.
[Reopening](TimeTravelZF/LinkVaultNumberRead.lean) reads the newest
entry even if an older key is identical. For an equation with no free
number slots beyond the witness, [closedReturn](TimeTravelZF/LinkVaultNumberTruth.lean)
restores the frame check when the receiving body is that same equation
and both input contexts pass their checks. General returns can change
the syntax or the bindings and require a stronger semantic invariant.

The [numerical label](TimeTravelZF/BookLabel.lean) of a fixed formula retains
its logical structure and numerical terms. It protects bound variables and
evaluates free slots in the current frame. Substitution commutes with
extending the frame, including under further numerical quantifiers.
For an existential equation, [labelledReturn](TimeTravelZF/LinkVaultLabel.lean)
recovers the receiving frame check from agreement of these labels, even
across different equations and frames.

[Walk.run](TimeTravelZF/BookWalk.lean) computes the label from a formula
code or opens a protected label at a supplied number. Its recursion decreases
the remaining allowance exactly at numerical quantifiers. For each pair
of quoted bodies, [returnBody](TimeTravelZF/BookWalkReturn.lean) transfers
agreement from quantified formulas to the instantiated and reopened bodies.
[onReturn](TimeTravelZF/LinkVaultCorrespondenceLift.lean) uses the actual
history lookup and proves the receiving context passes its equation check.
It also gives label agreement at the new head and at every lifted position
of the saved context. This requires an agreeing link to the frozen frame,
both input equation checks, the sending premise and the quoted contexts.
[Frozen.live](TimeTravelZF/LinkVaultGuard.lean) checks the current equations
and compares each denied body with its referenced formula in the saved frame.
[The archive test](TimeTravelZF/LinkVaultGuardArchive.lean) recovers this
check from the actual history slot. [Guarded](TimeTravelZF/LinkVaultGuardState.lean)
pairs these checks with the machine state at initialization, cuts, restriction
and the numerical call. [Quoted clashes](TimeTravelZF/LinkVaultGuardClash.lean)
recover the link from the archive and preserve the check across the return.
[returned](TimeTravelZF/LinkVaultGuardReturn.lean) proves the equation check,
the lifted tail links and the head label equality for a quoted numerical opening.
An exposed certificate child supplies its own annotation and reference.
The [parallel tree](TimeTravelZF/LinkVaultShadow.lean) stores one numerical
label per certificate node. A recursive test checks a negative node against
its own annotation and pointer. It checks each conjunct separately and opens
a numerical body using the witness in the physical certificate. The
[exposure proof](TimeTravelZF/LinkVaultShadowExpose.lean) recovers the
child's equation and reference checks for a quoted formula.

[One PRA induction](TimeTravelZF/LinkVaultShadowRouteProof.lean) preserves
the label tree through both retyping and transport, assuming structural
validity, a compatible target and the original numerical check.
[Tracked](TimeTravelZF/LinkVaultShadowTracked.lean) keeps the trees aligned
with the current and archived certificate lists. The checked steps include
quoted cuts, restriction, conjunction elimination, both witness openings,
[quoted clashes](TimeTravelZF/LinkVaultShadowClash.lean) and
[both instance calls](TimeTravelZF/LinkVaultShadowCall.lean). The calls
require the sender's quotation and premise, and recover the target label
from the archive.

[Allowance independence](TimeTravelZF/LinkVaultDynamicInduction.lean)
compares two traversals at equal depth with equal bindings. Both remaining
allowances must cover the current formula and stay below their initial
bounds. The [depth-zero comparison](TimeTravelZF/LinkVaultDynamicLiteral.lean)
identifies a closed numerical term with the tagged result of the machine
evaluator. Both inductions include arbitrary codes and zero. The resulting
[dynamic clash and cut proofs](TimeTravelZF/LinkVaultDynamicClash.lean)
require no quotations. [Conjunction introduction and elimination](TimeTravelZF/LinkVaultDynamicJoin.lean)
also work on runtime codes.

Why does opening an object witness leave numerical assertions unchanged?
The [scanner](TimeTravelZF/RenderedAction.lean) renames the object field of a
row, preserves numerical comparisons, and changes object depth only at an
object binder. The [PRA induction](TimeTravelZF/LinkVaultDynamicProjectInduction.lean)
uses three table addresses, one for renaming and one for each numerical
traversal. Each child has a smaller address in all three tables even if
renaming increases the code. This proves numerical agreement for arbitrary
runtime codes. [Object instantiation](TimeTravelZF/LinkVaultDynamicApply.lean)
and [witness opening](TimeTravelZF/LinkVaultDynamicWitness.lean) use that
agreement to preserve the saved and current certificates.
[Scanner cases](TimeTravelZF/LinkVaultDynamicBranch.lean) and
[context restrictions](TimeTravelZF/LinkVaultDynamicKeep.lean) pass the
updated state to a continuation. The same interface covers the
[bank](TimeTravelZF/LinkVaultDynamicBank.lean),
[common roof](TimeTravelZF/LinkVaultDynamicRoof.lean) and
[two graph rules](TimeTravelZF/LinkVaultDynamicGraph.lean).
The [combined case proof](TimeTravelZF/LinkVaultDynamicCases.lean)
uses the tracked invariant for 21 of the 23 scanner alternatives.
The [catalogue proof](TimeTravelZF/LinkVaultDynamicCatalogue.lean) handles
structural and quantifier sites, all seven graph instructions, common
roof and bank. Both proofs still take explicit premises for unresolved cases.

Why are insertion and collection different? Their saved frames have
nonzero kind. The [ordinary annotation](TimeTravelZF/LinkVaultSpecialFrame.lean)
forces kind zero, even with an arbitrary proof table. The machine already
dispatches a special return to zero. A [separate return proof](TimeTravelZF/LinkVaultSpecialReturn.lean)
uses zero as a marker because checked proof addresses are nonzero.
It preserves the frame on delivery. The [trigger calculations](TimeTravelZF/LinkVaultSpecialBatch.lean)
identify the actual marked dots in both batches and prove that the first
insertion denial stays live through the last draw, given the grade bounds.
These calculations leave the semantic gates, integration with the archive,
remaining producers and uniform progress open.

The [mixed archive](TimeTravelZF/LinkVaultSpecialMixedHistory.lean) checks
ordinary proof addresses against the rule table. At address zero it requires a
nonzero frame kind and a supplied primitive recursive test on the entire row.
[Copying](TimeTravelZF/LinkVaultSpecialMixedBatch.lean) moves both dot positions
and preserves the reference to the original row. The two insertion projections
refer to separate rows in the final log. Collection uses one row.
[All four returns](TimeTravelZF/LinkVaultSpecialMixedReturn.lean) take a checked
archive, a matching reference and live denial evidence. These are conditional
PRA constructions. The test still needs its graph and history proof, and
ordinary saved contexts still require the earlier proof-address certificates.

[Trigger page evidence](TimeTravelZF/LinkVaultSpecialSupportReturn.lean)
separates the page archived at tick k + 2 from the later marked page.
Both insertion records and the collection record recover the first page
and all three live dots after a return. The collection page contains the
[edge to the preceding roof](TimeTravelZF/LinkVaultSpecialSupportEdge.lean)
from each earlier parameter. A starting budget of at least three suffices
for two units on that page.

The [state-dependent log check](TimeTravelZF/LinkVaultSpecialSupportCheckLog.lean)
recomputes the earlier page from the frame tick and checks those points,
the budget and the collection edge. The [trigger frame test](TimeTravelZF/LinkVaultSpecialSupportCheckAdmit.lean)
checks formula scope, parameter bounds and the collection index. The
[lookup proofs](TimeTravelZF/LinkVaultSpecialSupportCheckCopy.lean) cover
both insertion records in the final log and a copied collection record.
This instance handles tags 3 through 5.

The [source check](TimeTravelZF/LinkVaultSpecialSupportCheckSourceRule.lean)
ties each trigger to its exact hole, empty dependency lists and grade bounds.
The [PRA induction](TimeTravelZF/LinkVaultSpecialSupportCheckSourceWeightInduction.lean)
proves grade preservation for embedded scoped formulas under index renaming.
A separate list of labels has one entry per archive tick, with zero for
unlabelled ticks. The two insertion rows share the label at the second birth.
[Copied reads](TimeTravelZF/LinkVaultSpecialSupportCheckSourceCopy.lean)
preserve the original source. The caller supplies compatibility, which
records shape and grade. Semantic matching of arguments, deriving the
incoming credit from the live machine state, other special kinds and
integration into nested contexts remain open.

A saved denial can have the right formula code and still refer to the wrong
point. The TripAgreement files check each saved object against its current
representative. The two histories supply an edge at their shared index.
On return the graph joins that edge to the shifted caller equality at a
bounded intermediate point. The finite list check keeps the saved coordinates
fixed through draws and copies and shifts the caller's coordinates on copying.
Rows.insertion and Rows.collection establish this check for the trigger frames
from live incoming object bindings. Rows.copiedNote and Rows.recovered give
agreement at any valid index on the restored board. Comparing the actual
formula occurrences across renamings and preserving this evidence throughout
the nested scanner remain open.

Rows.openSeal and Rows.openCopied add the member in slot zero. Its edge
comes from the mark history and the frozen lower relation. The remaining
slots use the key histories. Rows.reindexedReturn also permits a common
list of source indices to drop, repeat or reorder slots. Each selected
entry must have a successful lookup, including entries of value zero.
The formula transformations still need to supply the corresponding
occurrence indices.

TripAgreementOccurrence compares a pair of object occurrences under a
specified number of object binders. Bound references must coincide.
Free references must denote live points related in both directions.
Opening one binder separates the witness index from both deeper bound
indices and older free indices. The proof applies to lifting and
instantiation on either side, using symmetry. TripAgreementMixedAtom
checks the mixed row's numerical field separately. Occurrence.copiedInstance
uses an in-range argument and two in-range body indices to compare both
object fields of the actual instantiated equality, membership or precedence
atom on the restored board. These are coordinate conclusions.

ObjectWalk now gives a primitive recursive comparison of object occurrences
in compound formulas. Its two formula codes have independent allowances.
Only an object quantifier lowers the allowances. Both constructor and
elimination proofs use strictly earlier table entries for the children.
Numerical fields remain the responsibility of the separate numerical
projection. For the code of ∃v. v ∈ x, exampleIntro and exampleElim
identify the exact test with agreement of the first free arguments.
rejectUnderBinder rules out matching two copies of this code with
inequivalent first arguments. The comparison still needs a uniform
preservation proof across transformations of arbitrary formulas and
integration with the scanner.

ObjectWalk.Pass.transfer proves preservation under changes of both
recursion bounds and under opening one object binder. It uses quantifier-free
induction over pairs of table addresses. Both addresses decrease at every
child. The old and new depths differ by one when opening, and descending
under another object binder increases both depths by one. This preserves
the distinction between the opened variable and any inner bound variables.
Pass.underObject works for arbitrary compared bodies, including different
codes. Pass.afterCopy and Pass.sealed recover the witness agreement from
the histories. They require the parent comparison on the returned board.
Transport of that parent comparison across board changes and syntactic
renaming still needs a separate proof.

ObjectWalk.Joint proves the board changes for a draw, a frozen page,
and a copy of both environments. A total lookup alone does not justify
shifting. An empty list and a singleton containing zero agree at index
zero before a copy. Only the singleton entry shifts. Joint.inScope runs
the same comparison on lists of ones and a test graph containing just
the edge (1,1). Every successful free lookup must then be present on both
sides. This graph is an input to an arithmetic test and makes no claim
about reachable game boards. Joint.prove combines two comparisons by
induction over their common table address. Joint.copyAndOpen and
Joint.frozenOpen apply the resulting rules to object witnesses.
A frozen environment compared with a separately shifted caller still
requires a link between their bindings.

ObjectWalk.Mixed records the exact live image of each saved coordinate
in the key history. At a free occurrence the left variable selects
that image. The caller's variable can have a different index. The
live comparison joins the image to the caller's point, and the return
joins the saved point to the shifted caller. Joint.underHyp keeps the
history evidence available throughout quantifier-free induction.
Mixed.afterCopy and Mixed.sealed prove the mixed return from this
live comparison. Mixed.reversedReturn checks the two fields when the
caller swaps the arguments of membership. The scanner still needs to
establish the live comparison when it transforms a formula.

Relabel.launch proves by PRA induction that a right-hand renaming
preserves comparison whenever it preserves the paired occurrences.
Relabel.liftValid and Relabel.instantiateValid discharge that premise
for lifting and substitution. Relabel.returnAt opens a saved binder at
slot i and substitutes a caller slot b. It requires both range checks
and agreement of the live arguments. Relabel.copiedInstance handles a
substitution made before another copy. The scanner must supply these
premises from its instruction and history checks.

Relabel.checkedArgument extracts both bounds and the live edge from
a membership comparison. Relabel.answerSelected allows a permutation
or repeated slots. Relabel.answerFrame recovers the actual saved head
after a draw and copy. The two insertion frames and the collection
frame give the membership comparison from their initialized histories
and a bound for the second slot. The scanner still owes the comparison
of the quantified formulas and the second slot bound.

For the actual outer atoms of the three special instructions,
Relabel.readLeft, readRight and readCollection obtain the second
slot directly from the archive. The opened insertion frame uses
position one. Collection uses the original argument index plus two.
These proofs require the history relation and witness agreement.
Relabel.readInner also recovers the fixed membership test at slot
two under the second collection binder given both witness agreements.
For arbitrary scoped formulas, Commute.Embed.renameFormula commutes
renaming with the direct embedding used in trigger matrices.
Relabel.leftMatrix, rightMatrix and collectionMatrix recover scope
from the actual archive hit. They transport a comparison against
the original embedding to one against the compiled matrix, with
the saved representative inserted and the collection arguments
interchanged. The scanner still needs to provide the original
comparison.

Reverse.flipValid exchanges the two roles by PRA induction on
the original walk address. Reverse.left and Reverse.right assemble
the insertion bodies. Reverse.innerBody compiles both sides of the
collection comparison in the same order and joins the slot-two
membership test. These results require the original quantified
comparison, live witness agreements and saved history evidence.

[Scoped.archived](TimeTravelZF/TripAgreementScopedDispatch.lean)
derives the comparison for the archived source formula itself.
It uses the checked archive state, a hit at a special address and
the history rows for the saved environment. All three cases are
handled before a witness is supplied. Scoped.fromRows proves the
underlying scope result by quantifier-free induction, keeping enough
space for both the original formula and its embedding. The order
atom of right insertion uses the same slots as membership, with
separate checks for the changed parent code. The archived source
and the actual caller may still differ. The scanner must maintain
the history rows and connect this comparison to the caller.

[Track.insertCallers and Track.collectCaller](TimeTravelZF/TripAgreementTrackInstruction.lean)
derive the initial comparison from the same premises used by the
archive instructions. Track.caller records the physical ticket,
reference, frame, live history image, shape, numerical comparison and
object comparison. A draw, log extension, object lift or paid copy
preserves this information. Track.useCaller recovers the reference
and both comparisons for the caller on return. The general scanner
still needs a simultaneous invariant for every pending call.

Track.pending ties one denial to its payload, annotation and reference
at the same list index. Restriction uses the actual first match.
A new head shadows a matching entry and preserves selection for a
different formula. Given a tracked selected entry and the saved archive,
the clash, split and two instance instructions advance the physical
scanner even when the requesting formula differs from the source.
The resulting synchronization alone does not supply the next invariant.

Track.Batch.allRows checks every top-level denial in a finite context,
including those with nonzero proof addresses.
Each row stores its annotation, reference and current image list.
Two additional list checks tie the first two fields to the scanner's
parallel lists. The comparison uses the source and frame read from
these fields. The check survives extension, restriction, drawing and
log append. On a zero-address denial the four instructions now read
their evidence directly from this check. Object lifting acts on the
whole denial before recovering the comparison on its body. Numerical
lifting on quoted contexts preserves object comparisons by structural
recursion on the quoted formula. Both steps preserve all old rows.
Adding the new head requires the corresponding row condition.

The archived tail retains its indices. Batch.saveRows, drawSaved,
tripSaved and returnTail preserve its check through the page operations.
Only the incoming argument is sent. Its rank pays for the copy in
the clash, split and compatible instance cases. Batch.splice joins a
saved coordinate to the copied argument through three edges in the
new graph, including coincident intermediate vertices.

ObjectWalk.Triple.atReturn extends the three-edge calculation to
arbitrary formula codes by quantifier-free induction. The receiver
and the argument compare with the same live formula. Their depths
are synchronized under object binders, with separate scope checks.
Batch.resumeClash derives the incoming row in the receiver's bindings
and joins it to the saved context. Batch.selectedReturn reads the
receiver and its history from the same selected occurrence.

Track.Batch.Pages.state pairs the live row check with a list of saved
packet lists indexed by the log. Each entry checks the saved context
against the page and frame recorded at its own index. Pages.atClash
retrieves the selected tail directly from this invariant. The proof
also transports all archived comparisons to the new board. Pages.atSourceCut
stores the outgoing rows, while insertion and collection preserve the
old context and reserve two and one empty slots respectively. The
trigger lemmas concern the old context only. Pages.atObject and
Pages.atNumber transport the active rows under binders. The numerical
case uses a quoted context.

A witness inside the incoming proof may have been chosen after the
page was saved. ObjectWalk.Nested.route keeps a separate possibility
for each coordinate. A saved coordinate carries two history lookups.
A later witness is the shifted copy of its live value. In the latter
case two copied edges meet at a common vertex, so closure in the new
graph gives the comparison. Nested.object verifies the shift in the
actual sent payload from the ticket's width equation. It requires
self-agreement of the live witness. Nested.denial supplies the resulting
object comparison at the end of a path.

ProofTree.valid checks a coded tree by primitive recursion. At a pair
it checks both children against the corresponding payloads. At each
witness it checks the extended frame. An object witness must agree
with itself on the board. At a denial the active row check supplies
the caller. ProofTree.objectWalk recovers the witness evidence and
transports it to the physical copy. The reconstruction lemmas for
pairs and witnesses require valid copied children. The leaf lemma
uses the rank bound and numerical and formula comparisons.
ProofTree.Path reconstructs each request from its reversed path.
At height H, the path code at depth i is bounded by M(i), where
M(0) = 1 and M(i+1) = (M(i)+1)^2. Pair the path with M(H) plus
the remaining fuel. The upper bound for either child falls below
the parent's address even as bindings grow. Path.both verifies both
recursive lookups. Path.initial and Path.childQuery give the PRA
induction rule for a primitive recursive test at such addresses.
Instantiating the rule with the full copying invariant, including
numerical agreement under witnesses, remains open.

Batch.sourceCut adds the ordinary receiver for a cut whose formula
is the rendering of a source formula scoped at the current object depth.
ImageScope.preserve proves scope preservation in PRA by induction on
coded formulas. The atomic case substitutes two in-range slots into a
scoped template. The binder case increases the depth by one.
An arbitrary scanner cut need not be scoped. Carrying scope through
compiled occurrences, including generated cuts, remains open.

For [object instances](TimeTravelZF/LinkVaultBookApply.lean) the premise
is taken directly from the quoted child. Structural induction proves
[shape and grade compatibility](TimeTravelZF/LinkBookRename.lean) for
object renaming and numerical substitution. The [object witness](TimeTravelZF/LinkVaultBookWitness.lean)
retypes the saved certificates by position in the lifted context. This
preserves distinct occurrences even when the same formula occurs twice.
These proofs avoid applying the restricted target renamer to mixed
syntax. Compatibility alone gives no equality of interpreted formulas.

A checked calculation can use hypotheses from its context. To rule out
a derivation of successor equal to zero, the [numerical check](TimeTravelZF/BookGuard.lean)
tests every top-level numerical equation against the current frame.
[Calculation replay](TimeTravelZF/BookArithmetic.lean) builds PRA
deductions from those hypotheses, with the [evaluation equations](TimeTravelZF/BookValue.lean)
connecting the deductions to the actual machine reads.
[The conditional dispatcher](TimeTravelZF/LinkVaultNumerical.lean)
eliminates the nonzero case in both tables when the check holds.
The check is preserved on restrictions, negative extensions, and the
lifted tails of quoted witness contexts. It still needs justification
for new positive entries, including those received after a return.

[Depth](TimeTravelZF/ReplaceDepth.lean) checks the saved join proof at
width five and the raw membership proof at width seven. Inclusion in any
scoped context now suffices to type their lowered weakenings. This is a
Lean theorem about trees. [Case analysis](TimeTravelZF/ReplaceCases.lean)
gives the PRA elimination rule for the concrete scanner. It separates
arithmetic leaves and enumerates all other alternatives with the original
child results. Each alternative still needs its execution argument.

## Reuse and limits

The dependency [wxkj99/PTO-ZF](https://github.com/wxkj99/PTO-ZF/tree/c9407281940570d07d9691de4b83eb303123ec5e)
is pinned as a Git submodule. This build uses its `Dots.Graph` directly.
[GraphFacts](TimeTravelZF/GraphFacts.lean) proves the needed closure properties.
Upstream `Dots.zf_pto_dots` concerns a different game and a Lean ordinal equality.
Its seed is empty, its writes are homogeneous, and its fold uses three credit
bounds. [Budget](TimeTravelZF/Budget.lean) checks the numerical part of a
possible comparison with initial control 3N+2. The direct replay uses no
transfer of termination from that game.

The outstanding work includes verifying the numerical implementation
of the arithmetic translation in PRA and the bounded counterexample
deductions. Full reflection also
requires the local history-family deductions for all formulas and parameters,
a numerical U-proof checker and a uniform proof in PRA
that the generator succeeds. The fixed-instance deductions do not give this
uniform proof.
