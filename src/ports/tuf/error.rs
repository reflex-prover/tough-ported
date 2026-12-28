//! Port of tough/src/error.rs and tough/src/schema/error.rs: the kinds of error.
//!
//! [port, T4] an error is its kind; upstream's also carries what to print.
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub enum TransportErrorKind { UnsupportedUrlScheme, FileNotFound, Other }

#[derive(Clone, Copy)]
pub enum Error {
    // schema
    DuplicateKeyId, SignatureThreshold, MissingRole, RoleNotFound,
    // of a name
    UnsafeTargetNameDotDot, UnsafeTargetNameEmpty, UnsafeTargetNameSlash, TargetNameRootMissing, TargetNameComponentsEmpty,
    // of the metadata
    ParseTrustedMetadata, VerifyTrustedMetadata, ParseMetadata, VerifyMetadata, MaxUpdatesExceeded, OlderMetadata, ExpiredMetadata,
    TimestampMetaLength, MissingSnapshotMeta, OlderSnapshotInTimestamp, MetaMissing, VersionMismatch, SnapshotTargetsMetaMissing,
    SnapshotRoleMissing, SnapshotRoleRollback, DelegatedRolesNotConsistent, InvalidPath, TargetNotFound, SystemTimeSteppedBackward,
    /// [fix F6]: a delegated role has the file name of a top-level role or of the latest known time
    ReservedRoleName,
    // of a download
    Transport(TransportErrorKind), HashMismatch, MaxSizeExceeded,
    // of saving
    SaveTargetNotFound, SaveTargetUnsafePath, SaveTargetNoParent, SaveTargetOutdir, CacheTargetMissing, InvalidTargetName,
    // a call to the host failed
    JoinUrl, ParseUrl, JsonSerialization, DatastoreOpen, DatastoreSerialize, DatastoreCreate, DatastoreRemove, FileWrite,
    CacheFileWrite, CacheDirectoryCreate, AbsolutePath, DirCreate, NamedTempFileCreate, NamedTempFilePersist, SaveTargetOutdirCanonicalize,
}

pub type Result<T> = core::result::Result<T, Error>;

} // verus!
