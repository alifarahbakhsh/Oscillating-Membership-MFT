include "model.dfy"
include "lemmas.dfy"

module proof {
    import opened Model
    import opened Lemmas

    method Execution(initState: State, minWorkers: nat, timeoutCM: nat, tSleep: nat, tWakeup: nat)
    // This method implements an execution starting from the state initState. The initial state
    // encodes the initial states of the workers and the initial list of pending events. I have
    // expressed only the stabilization phase of the execution, where the goal is to reach the
    // good state numActive >= minworkers. I have framed it as a while loop; when the loop
    // terminates, the stabilization stage is over. Our obligation, therefore, is to help Dafny
    // prove that the loop terminates. We rely on a scheduler to obtain the proof, which we express
    // with the IsStabilizingScheduler() predicate.
    // TODO: Explain the two states of the execution: flushing, and landing.
    //      1. Input:
    //          a. The initial state iniState.
    //          b. The minimum number of workers required, minWorkers.
    //          c. The cluster manager timeout, timeoutCM.
    //          d. The time it takes for a sleep command to take effect, tSleep.
    //          e. The time it takes for a wakeup command to take effect, tWakeup.
    requires StateTypeChecks(initState)
    requires IsStabilizingScheduler(timeoutCM, tSleep, tWakeup)
    requires IsValidInitialConfig(initState, minWorkers, timeoutCM)
    requires TimersAreValid(timeoutCM, tSleep, tWakeup)
    requires IsRecovering(initState, minWorkers)
    // In the initial state, the number or pending trigger sleep events should not be more than the active workers. I can express this by ensuring that sleep events correspond to a valid agent id (this is pendingTypeCheck).
    // I am assuming that each sleep event will happen at an active worker, which seems to be correct.
    requires remainingTriggerSleeps(initState, initState.time, lastTriggerSleepTime(initState, getHighestTimestep(initState.pending.Keys))) <= numActive(initState.workers)
    {
        var currState := initState;
        var nextState := initState;

        var lastTrigger := lastTriggerSleepTime(initState, getHighestTimestep(initState.pending.Keys));

        // Phase 1: flushing the initial pending sleep events out.
        NegativeTimeUntilTriggerSleepThenZeroTriggerSleepRemaining(nextState);
        //assert currState == nextState == initState;
        //assert currState.pending == nextState.pending == initState.pending;
        //assert getHighestTimestep(nextState.pending.Keys) == getHighestTimestep(currState.pending.Keys) == getHighestTimestep(initState.pending.Keys);
        assert lastTrigger <= getHighestTimestep(nextState.pending.Keys);

        while remainingTriggerSleeps(nextState, nextState.time, lastTrigger) > 0
        invariant lastTrigger <= getHighestTimestep(nextState.pending.Keys) && lastTrigger <= getHighestTimestep(currState.pending.Keys)
        invariant 
        invariant currState != nextState && timeUntilNextTriggerSleep(currState, currState.time) <= timeUntilNextTriggerSleep(nextState, nextState.time) ==> remainingTriggerSleeps(nextState, nextState.time, lastTrigger) < remainingTriggerSleeps(currState, currState.time, lastTrigger)
        invariant timeUntilNextTriggerSleep(nextState, nextState.time) < 0 ==> remainingTriggerSleeps(nextState, nextState.time, lastTriggerSleepTime(nextState, getHighestTimestep(nextState.pending.Keys))) == 0
        invariant HighestTimestepIncreases(currState, nextState)
        decreases timeUntilNextTriggerSleep(nextState, nextState.time), remainingTriggerSleeps(nextState, nextState.time, lastTriggerSleepTime(nextState, getHighestTimestep(nextState.pending.Keys)))
        {
            currState := nextState;
            nextState := Step(currState, timeoutCM, tSleep, tWakeup);
            NegativeTimeUntilTriggerSleepThenZeroTriggerSleepRemaining(nextState);
        }


        // while numActive(nextState) < minWorkers
        // // Questions to be resolved:
        // //  1. What if the initial state is a good state where numActive >= minWorkers? Shall I change the invariants to encorporate this?
        // invariant SleepsDecrease(currState, nextState)
        // invariant numPendingSleeps(currState) == 0 ==> numActive(currState) <= numActive(nextState)
        // invariant !isFirstItr ==> NextWakeupCloser(currState, nextState)
        // // The decreases annotation is not correct. numActive might remain constant for a few steps, or even temporarily decrease.
        // decreases minWorkers - numActive(nextState)
        // {
        //     if isFirstItr { isFirstItr := false; }
        //     currState := nextState;
        //     nextState := Step(currState);
        // }
    }
}